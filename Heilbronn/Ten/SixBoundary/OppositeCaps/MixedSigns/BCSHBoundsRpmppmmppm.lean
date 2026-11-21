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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmmpp

/-! The scalar contradiction of the BC/SH route BoundsRpmppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmppm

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

def facts : List SFact := [Bracket.fact (6,9,2) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3336601590937/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23915029118949/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((9664014289/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((932976903477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22272188333433/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-536822891/6250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-15064164779/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-47933282779/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2119927082859/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1712749703477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-118904100229/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-475002270482847/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨146, false, (33131449/50200000)⟩, ⟨369, false, (22833255653729/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (66544621/125500000)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (4062805489/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (2082142445029/3137500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3537538371/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (42683362282861/125500000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (22833255653729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((22833255653729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (66544621/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((66544621/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (651289169/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((651289169/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52658471271/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52658471271/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (4062805489/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((4062805489/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2082142445029/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2082142445029/3137500000000))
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
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3537538371/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3537538371/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138765501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (65634225889439/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-65634225889439/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (58063861/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-58063861/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (42683362282861/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-42683362282861/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (6428541543771107/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6428541543771107/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (3931747833/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3931747833/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (1,[56, 239]), (-1,[26, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 4 5 1 0 2 true (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 47, 34], ⟨245, true, (298301/1000000)⟩⟩, ⟨.polynomial 1, [68, 57, 67, 58, 11], ⟨36, true, (26529/250000)⟩⟩, ⟨.polynomial 2, [53, 49, 52, 50, 8], ⟨126, true, (139379/1000000)⟩⟩, ⟨.polynomial 3, [70, 46, 69, 47, 24], ⟨389, true, (27599/250000)⟩⟩, ⟨.polynomial 4, [72, 44, 2, 46, 23], ⟨356, true, (88767/500000)⟩⟩, ⟨.polynomial 5, [3, 43, 71, 45, 24], ⟨369, true, (142651/1000000)⟩⟩, ⟨.polynomial 6, [48, 42, 47, 46, 9], ⟨138, true, (56639/500000)⟩⟩, ⟨.polynomial 7, [58, 33, 4, 37, 7], ⟨127, true, (14679/125000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (14679/125000)⟩, ⟨138, true, (56639/500000)⟩, ⟨369, true, (142651/1000000)⟩, ⟨356, true, (88767/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨126, true, (139379/1000000)⟩, ⟨36, true, (26529/250000)⟩, ⟨245, true, (298301/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 33, 64, 48, 9], ⟨16, true, (15267/125000)⟩⟩, ⟨.polynomial 9, [72, 36, 63, 41, 22], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [76, 41, 70, 53, 25], ⟨359, true, (164503/1000000)⟩⟩, ⟨.polynomial 11, [77, 34, 66, 5, 22], ⟨379, true, (41039/250000)⟩⟩, ⟨.polynomial 12, [68, 8, 66, 6, 29], ⟨689, true, (155731/1000000)⟩⟩, ⟨.polynomial 13, [73, 3, 67, 44, 28], ⟨589, true, (111679/1000000)⟩⟩, ⟨.polynomial 14, [69, 1, 68, 37, 25], ⟨789, true, (83361/500000)⟩⟩, ⟨.polynomial 15, [14, 74, 50, 84, 66, 76, 19], ⟨47, true, (62737/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (62737/500000)⟩, ⟨789, true, (83361/500000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨689, true, (155731/1000000)⟩, ⟨379, true, (41039/250000)⟩, ⟨359, true, (164503/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨16, true, (15267/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 70, 41, 83, 54, 73, 28], ⟨369, true, (7899/50000)⟩⟩, ⟨.polynomial 17, [6, 87, 77, 70, 83, 64, 37], ⟨269, true, (60347/500000)⟩⟩, ⟨.polynomial 18, [82, 11, 75, 63, 81, 58, 37], ⟨468, true, (12047/100000)⟩⟩, ⟨.polynomial 19, [18, 59, 66, 64, 69, 61, 27], ⟨456, true, (18513/100000)⟩⟩, ⟨.polynomial 20, [70, 59, 66, 65, 69, 60, 28], ⟨467, true, (117613/1000000)⟩⟩, ⟨.polynomial 21, [93, 4, 68, 87, 91, 10, 28], ⟨56, true, (35617/250000)⟩⟩, ⟨.polynomial 22, [95, 51, 73, 83, 93, 55, 38], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 23, [90, 46, 19, 81, 77, 60, 40], ⟨678, true, (101139/1000000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (101139/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (35617/250000)⟩, ⟨467, true, (117613/1000000)⟩, ⟨456, true, (18513/100000)⟩, ⟨468, true, (12047/100000)⟩, ⟨269, true, (60347/500000)⟩, ⟨369, true, (7899/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 15, 64], ⟨13, true, (80313/250000)⟩⟩, ⟨.polynomial 25, [23, 83, 62], ⟨37, true, (73029/250000)⟩⟩, ⟨.polynomial 26, [43, 81, 14], ⟨37, false, (144083/250000)⟩⟩, ⟨.polynomial 27, [91, 84, 8], ⟨48, true, (30647/100000)⟩⟩, ⟨.polynomial 28, [81, 10, 11], ⟨239, true, (185837/500000)⟩⟩, ⟨.polynomial 29, [79, 76, 9], ⟨245, true, (37113/100000)⟩⟩, ⟨.polynomial 30, [7, 22, 59], ⟨125, true, (342091/1000000)⟩⟩, ⟨.polynomial 31, [61, 10, 57], ⟨146, true, (303613/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (303613/1000000)⟩, ⟨125, true, (342091/1000000)⟩, ⟨245, true, (37113/100000)⟩, ⟨239, true, (185837/500000)⟩, ⟨48, true, (30647/100000)⟩, ⟨37, false, (144083/250000)⟩, ⟨37, true, (73029/250000)⟩, ⟨13, true, (80313/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 27, 10, 30, 4, 76, 64], ⟨468, true, (68119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [6, 70, 91, 31, 87, 29, 18], ⟨689, true, (10747/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 64, 93, 18, 94, 65, 62], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 64, 94, 96, 105, 82, 32], ⟨267, true, (19907/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 65, 95, 97, 100, 16, 4], ⟨467, true, (135659/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [48, 60, 92, 95, 55, 54], ⟨37, false, (284841/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [49, 61, 93, 96, 104, 21], ⟨379, true, (167163/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 62, 94, 97, 104, 19, 70], ⟨457, true, (15863/125000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (15863/125000)⟩, ⟨379, true, (167163/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨467, true, (135659/1000000)⟩, ⟨267, true, (19907/200000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (10747/50000)⟩, ⟨468, true, (68119/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (15863/125000)⟩, ⟨379, true, (167163/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨467, true, (135659/1000000)⟩, ⟨267, true, (19907/200000)⟩, ⟨579, true, (28993/250000)⟩, ⟨689, true, (10747/50000)⟩, ⟨468, true, (68119/500000)⟩, ⟨125, true, (342091/1000000)⟩, ⟨245, true, (37113/100000)⟩, ⟨239, true, (185837/500000)⟩, ⟨37, true, (73029/250000)⟩, ⟨13, true, (80313/250000)⟩, ⟨678, true, (101139/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨456, true, (18513/100000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨356, true, (88767/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2082142445029/3137500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 20, 26, 35, 36, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 77, 79, 80, 81, 82, 83, 84, 85, 87, 90, 91, 92, 95, 96, 97, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [25, 6, 59, 60, 72, 57, 10], ⟨236, true, (15321/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [25, 18, 55, 0, 71, 13, 64], ⟨16, true, (151467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [26, 19, 56, 1, 70, 13, 64], ⟨67, true, (14699/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [25, 18, 57, 58, 59, 11], ⟨126, true, (139647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [26, 19, 58, 59, 25, 49], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 44, 8, 47, 76, 75, 74], ⟨27, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 45, 9, 48, 62, 2], ⟨127, true, (124329/1000000)⟩⟩, ⟨.polynomial 32, [16, 42], ⟨45, true, (195141/1000000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (195141/1000000)⟩, ⟨127, true, (124329/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (139647/1000000)⟩, ⟨67, true, (14699/125000)⟩, ⟨16, true, (151467/1000000)⟩, ⟨236, true, (15321/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [21, 44], ⟨89, true, (700989/1000000)⟩⟩, ⟨.polynomial 34, [13, 48], ⟨124, true, (139877/200000)⟩⟩, ⟨.polynomial 35, [74, 70, 17], ⟨48, true, (161119/500000)⟩⟩, ⟨.polynomial 36, [73, 69, 16], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 37, [9, 70, 48], ⟨69, true, (37949/125000)⟩⟩, ⟨.polynomial 38, [27, 6, 54], ⟨125, true, (87247/250000)⟩⟩, ⟨.polynomial 39, [61, 15, 51], ⟨139, true, (353163/1000000)⟩⟩, ⟨.polynomial 40, [57, 18, 54], ⟨146, true, (321659/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (321659/1000000)⟩, ⟨139, true, (353163/1000000)⟩, ⟨125, true, (87247/250000)⟩, ⟨69, true, (37949/125000)⟩, ⟨59, true, (75493/250000)⟩, ⟨48, true, (161119/500000)⟩, ⟨124, true, (139877/200000)⟩, ⟨89, true, (700989/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [82, 3, 81, 76, 41], ⟨36, true, (108979/1000000)⟩⟩, ⟨.polynomial 2, [7, 71, 72, 3, 39], ⟨126, true, (70651/500000)⟩⟩, ⟨.polynomial 4, [85, 66, 1, 68, 51], ⟨356, true, (44983/250000)⟩⟩, ⟨.polynomial 7, [9, 58, 1, 61, 14], ⟨127, true, (125379/1000000)⟩⟩, ⟨.polynomial 9, [9, 36, 11, 64, 48], ⟨489, true, (28859/250000)⟩⟩, ⟨.polynomial 10, [86, 64, 9, 72, 51], ⟨359, true, (17169/100000)⟩⟩, ⟨.polynomial 13, [10, 1, 13, 65, 52], ⟨589, true, (119701/1000000)⟩⟩, ⟨.polynomial 14, [81, 29, 14, 59, 49], ⟨789, true, (179711/1000000)⟩⟩]
def state7 : List Endpoint := [⟨789, true, (179711/1000000)⟩, ⟨589, true, (119701/1000000)⟩, ⟨359, true, (17169/100000)⟩, ⟨489, true, (28859/250000)⟩, ⟨127, true, (125379/1000000)⟩, ⟨356, true, (44983/250000)⟩, ⟨126, true, (70651/500000)⟩, ⟨36, true, (108979/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [33, 85, 69, 18, 14, 86, 44], ⟨47, true, (34603/250000)⟩⟩, ⟨.polynomial 16, [73, 16, 63, 91, 10, 85, 52], ⟨369, true, (168003/1000000)⟩⟩, ⟨.polynomial 17, [4, 95, 14, 25, 91, 80, 60], ⟨269, true, (134081/1000000)⟩⟩, ⟨.polynomial 19, [36, 75, 81, 80, 82, 77, 50], ⟨456, true, (195393/1000000)⟩⟩, ⟨.polynomial 22, [99, 69, 18, 90, 98, 28, 59], ⟨257, true, (136511/1000000)⟩⟩, ⟨.polynomial 23, [95, 65, 47, 26, 20, 75, 61], ⟨678, true, (13147/125000)⟩⟩, ⟨.polynomial 24, [13, 28, 78], ⟨13, true, (176723/500000)⟩⟩, ⟨.polynomial 25, [14, 28, 77], ⟨37, true, (319571/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (319571/1000000)⟩, ⟨13, true, (176723/500000)⟩, ⟨678, true, (13147/125000)⟩, ⟨257, true, (136511/1000000)⟩, ⟨456, true, (195393/1000000)⟩, ⟨269, true, (134081/1000000)⟩, ⟨369, true, (168003/1000000)⟩, ⟨47, true, (34603/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [31, 5, 6], ⟨239, true, (106163/250000)⟩⟩, ⟨.polynomial 29, [88, 87, 5], ⟨245, true, (381393/1000000)⟩⟩, ⟨.polynomial 30, [5, 14, 75], ⟨125, true, (35489/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [37, 81, 32, 18, 26, 53, 11], ⟨689, true, (220069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 10, 23, 19, 25, 88, 15], ⟨468, true, (7107/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 79, 98, 12, 25, 80, 77], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 79, 99, 100, 107, 92, 20], ⟨267, true, (49903/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 80, 100, 101, 103, 11, 23], ⟨467, true, (2182/15625)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (2182/15625)⟩, ⟨267, true, (49903/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (7107/50000)⟩, ⟨689, true, (220069/1000000)⟩, ⟨125, true, (35489/100000)⟩, ⟨245, true, (381393/1000000)⟩, ⟨239, true, (106163/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨467, true, (2182/15625)⟩, ⟨267, true, (49903/500000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (7107/50000)⟩, ⟨689, true, (220069/1000000)⟩, ⟨125, true, (35489/100000)⟩, ⟨245, true, (381393/1000000)⟩, ⟨239, true, (106163/250000)⟩, ⟨37, true, (319571/1000000)⟩, ⟨13, true, (176723/500000)⟩, ⟨678, true, (13147/125000)⟩, ⟨257, true, (136511/1000000)⟩, ⟨456, true, (195393/1000000)⟩, ⟨369, true, (168003/1000000)⟩, ⟨589, true, (119701/1000000)⟩, ⟨489, true, (28859/250000)⟩, ⟨356, true, (44983/250000)⟩, ⟨69, true, (37949/125000)⟩, ⟨48, true, (161119/500000)⟩, ⟨124, true, (139877/200000)⟩, ⟨45, true, (195141/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨67, true, (14699/125000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2082142445029/3137500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 21, 27, 29, 30, 32, 34, 35, 37, 42, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [32, 42, 63, 23, 69, 13], ⟨379, true, (16913/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [33, 43, 64, 24, 21, 13, 50], ⟨457, true, (13313/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [34, 44, 65, 25, 20, 5, 17], ⟨478, true, (161251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [34, 7, 20, 67, 78, 65, 10], ⟨236, true, (128189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [34, 20, 64, 0, 77, 13, 71], ⟨16, true, (156831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 21, 65, 1, 26, 13, 71], ⟨67, true, (127611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [34, 18, 66, 67, 25, 11], ⟨126, true, (142097/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [29, 52, 7, 55, 26, 0], ⟨127, true, (62749/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (62749/500000)⟩, ⟨126, true, (142097/1000000)⟩, ⟨67, true, (127611/1000000)⟩, ⟨16, true, (156831/1000000)⟩, ⟨236, true, (128189/1000000)⟩, ⟨478, true, (161251/1000000)⟩, ⟨457, true, (13313/100000)⟩, ⟨379, true, (16913/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [14, 49], ⟨45, true, (100269/500000)⟩⟩, ⟨.polynomial 33, [19, 51], ⟨89, true, (352513/500000)⟩⟩, ⟨.polynomial 34, [11, 55], ⟨124, true, (87457/125000)⟩⟩, ⟨.polynomial 35, [79, 75, 14], ⟨48, true, (16407/50000)⟩⟩, ⟨.polynomial 36, [78, 75, 14], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 37, [7, 76, 55], ⟨69, true, (313611/1000000)⟩⟩, ⟨.polynomial 38, [25, 6, 61], ⟨125, true, (355009/1000000)⟩⟩, ⟨.polynomial 39, [68, 14, 58], ⟨139, true, (35513/100000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (35513/100000)⟩, ⟨125, true, (355009/1000000)⟩, ⟨69, true, (313611/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (16407/50000)⟩, ⟨124, true, (87457/125000)⟩, ⟨89, true, (352513/500000)⟩, ⟨45, true, (100269/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [64, 16, 61], ⟨146, true, (20353/62500)⟩⟩, ⟨.polynomial 1, [87, 3, 86, 81, 48], ⟨36, true, (55073/500000)⟩⟩, ⟨.polynomial 2, [7, 78, 79, 3, 46], ⟨126, true, (2843/20000)⟩⟩, ⟨.polynomial 4, [90, 73, 1, 75, 58], ⟨356, true, (180909/1000000)⟩⟩, ⟨.polynomial 7, [9, 65, 1, 68, 42], ⟨127, true, (62773/500000)⟩⟩, ⟨.polynomial 9, [9, 35, 11, 71, 55], ⟨489, true, (119619/1000000)⟩⟩, ⟨.polynomial 10, [91, 71, 9, 79, 58], ⟨359, true, (172577/1000000)⟩⟩, ⟨.polynomial 13, [10, 1, 13, 72, 59], ⟨589, true, (122067/1000000)⟩⟩]
def state12 : List Endpoint := [⟨589, true, (122067/1000000)⟩, ⟨359, true, (172577/1000000)⟩, ⟨489, true, (119619/1000000)⟩, ⟨127, true, (62773/500000)⟩, ⟨356, true, (180909/1000000)⟩, ⟨126, true, (2843/20000)⟩, ⟨36, true, (55073/500000)⟩, ⟨146, true, (20353/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [87, 28, 14, 66, 56], ⟨789, true, (181509/1000000)⟩⟩, ⟨.polynomial 15, [31, 90, 76, 46, 14, 91, 52], ⟨47, true, (139597/1000000)⟩⟩, ⟨.polynomial 16, [80, 16, 70, 96, 10, 90, 59], ⟨369, true, (33749/200000)⟩⟩, ⟨.polynomial 17, [4, 99, 14, 23, 96, 87, 67], ⟨269, true, (68263/500000)⟩⟩, ⟨.polynomial 19, [34, 82, 88, 87, 89, 84, 57], ⟨456, true, (196839/1000000)⟩⟩, ⟨.polynomial 22, [103, 76, 18, 95, 102, 27, 66], ⟨257, true, (68657/500000)⟩⟩, ⟨.polynomial 23, [100, 72, 55, 24, 20, 82, 68], ⟨678, true, (106953/1000000)⟩⟩, ⟨.polynomial 24, [13, 26, 85], ⟨13, true, (359977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (359977/1000000)⟩, ⟨678, true, (106953/1000000)⟩, ⟨257, true, (68657/500000)⟩, ⟨456, true, (196839/1000000)⟩, ⟨269, true, (68263/500000)⟩, ⟨369, true, (33749/200000)⟩, ⟨47, true, (139597/1000000)⟩, ⟨789, true, (181509/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [14, 26, 84], ⟨37, true, (330757/1000000)⟩⟩, ⟨.polynomial 28, [29, 5, 6], ⟨239, true, (21673/50000)⟩⟩, ⟨.polynomial 29, [95, 94, 5], ⟨245, true, (382839/1000000)⟩⟩, ⟨.polynomial 30, [5, 14, 82], ⟨125, true, (17793/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 88, 30, 18, 24, 94, 33], ⟨468, true, (72291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [61, 89, 31, 19, 27, 62, 12], ⟨689, true, (110609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 86, 103, 12, 25, 87, 84], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 86, 104, 105, 111, 99, 20], ⟨267, true, (3997/40000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (3997/40000)⟩, ⟨579, true, (2979/25000)⟩, ⟨689, true, (110609/500000)⟩, ⟨468, true, (72291/500000)⟩, ⟨125, true, (17793/50000)⟩, ⟨245, true, (382839/1000000)⟩, ⟨239, true, (21673/50000)⟩, ⟨37, true, (330757/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨267, true, (3997/40000)⟩, ⟨579, true, (2979/25000)⟩, ⟨689, true, (110609/500000)⟩, ⟨468, true, (72291/500000)⟩, ⟨125, true, (17793/50000)⟩, ⟨245, true, (382839/1000000)⟩, ⟨239, true, (21673/50000)⟩, ⟨37, true, (330757/1000000)⟩, ⟨13, true, (359977/1000000)⟩, ⟨678, true, (106953/1000000)⟩, ⟨257, true, (68657/500000)⟩, ⟨456, true, (196839/1000000)⟩, ⟨369, true, (33749/200000)⟩, ⟨589, true, (122067/1000000)⟩, ⟨489, true, (119619/1000000)⟩, ⟨356, true, (180909/1000000)⟩, ⟨146, true, (20353/62500)⟩, ⟨69, true, (313611/1000000)⟩, ⟨48, true, (16407/50000)⟩, ⟨124, true, (87457/125000)⟩, ⟨45, true, (100269/500000)⟩, ⟨67, true, (127611/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (2082142445029/3137500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 20, 23, 26, 28, 29, 31, 34, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 47, 65, 66, 68, 11, 16], ⟨467, true, (70207/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 43, 64, 22, 70, 13], ⟨379, true, (6771/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 44, 65, 23, 22, 13, 51], ⟨457, true, (134473/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [35, 45, 66, 24, 21, 6, 17], ⟨478, true, (16543/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 6, 21, 68, 79, 66, 10], ⟨236, true, (32281/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [35, 20, 65, 0, 78, 13, 72], ⟨16, true, (157869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [36, 21, 66, 1, 28, 13, 72], ⟨67, true, (129029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [35, 18, 67, 68, 26, 11], ⟨126, true, (28453/200000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (28453/200000)⟩, ⟨67, true, (129029/1000000)⟩, ⟨16, true, (157869/1000000)⟩, ⟨236, true, (32281/250000)⟩, ⟨478, true, (16543/100000)⟩, ⟨457, true, (134473/1000000)⟩, ⟨379, true, (6771/40000)⟩, ⟨467, true, (70207/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [31, 53, 7, 56, 27, 0], ⟨127, true, (125563/1000000)⟩⟩, ⟨.polynomial 32, [14, 50], ⟨45, true, (100649/500000)⟩⟩, ⟨.polynomial 33, [19, 52], ⟨89, true, (706803/1000000)⟩⟩, ⟨.polynomial 34, [11, 56], ⟨124, true, (27991/40000)⟩⟩, ⟨.polynomial 35, [80, 76, 15], ⟨48, true, (165291/500000)⟩⟩, ⟨.polynomial 36, [79, 76, 14], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 37, [7, 77, 56], ⟨69, true, (315029/1000000)⟩⟩, ⟨.polynomial 38, [25, 6, 62], ⟨125, true, (355877/1000000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (355877/1000000)⟩, ⟨69, true, (315029/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (165291/500000)⟩, ⟨124, true, (27991/40000)⟩, ⟨89, true, (706803/1000000)⟩, ⟨45, true, (100649/500000)⟩, ⟨127, true, (125563/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [69, 14, 59], ⟨139, true, (14211/40000)⟩⟩, ⟨.polynomial 40, [65, 16, 62], ⟨146, true, (163207/500000)⟩⟩, ⟨.polynomial 1, [88, 3, 87, 82, 49], ⟨36, true, (110311/1000000)⟩⟩, ⟨.polynomial 2, [7, 79, 80, 3, 47], ⟨126, true, (142283/1000000)⟩⟩, ⟨.polynomial 4, [91, 74, 1, 76, 59], ⟨356, true, (22631/125000)⟩⟩, ⟨.polynomial 7, [9, 66, 1, 69, 44], ⟨127, true, (7849/62500)⟩⟩, ⟨.polynomial 9, [9, 35, 11, 72, 56], ⟨489, true, (60517/500000)⟩⟩, ⟨.polynomial 10, [92, 72, 9, 80, 59], ⟨359, true, (172687/1000000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (172687/1000000)⟩, ⟨489, true, (60517/500000)⟩, ⟨127, true, (7849/62500)⟩, ⟨356, true, (22631/125000)⟩, ⟨126, true, (142283/1000000)⟩, ⟨36, true, (110311/1000000)⟩, ⟨146, true, (163207/500000)⟩, ⟨139, true, (14211/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [10, 1, 13, 73, 60], ⟨589, true, (7677/62500)⟩⟩, ⟨.polynomial 14, [88, 27, 14, 67, 57], ⟨789, true, (182083/1000000)⟩⟩, ⟨.polynomial 15, [31, 91, 77, 48, 14, 92, 53], ⟨47, true, (139773/1000000)⟩⟩, ⟨.polynomial 16, [81, 16, 71, 97, 10, 91, 60], ⟨369, true, (84491/500000)⟩⟩, ⟨.polynomial 17, [4, 100, 14, 23, 97, 88, 68], ⟨269, true, (27383/200000)⟩⟩, ⟨.polynomial 19, [34, 83, 89, 88, 90, 85, 58], ⟨456, true, (197043/1000000)⟩⟩, ⟨.polynomial 22, [104, 77, 18, 96, 103, 27, 67], ⟨257, true, (68747/500000)⟩⟩, ⟨.polynomial 23, [101, 73, 56, 24, 20, 83, 69], ⟨678, true, (5367/50000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (5367/50000)⟩, ⟨257, true, (68747/500000)⟩, ⟨456, true, (197043/1000000)⟩, ⟨269, true, (27383/200000)⟩, ⟨369, true, (84491/500000)⟩, ⟨47, true, (139773/1000000)⟩, ⟨789, true, (182083/1000000)⟩, ⟨589, true, (7677/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [13, 26, 86], ⟨13, true, (18059/50000)⟩⟩, ⟨.polynomial 25, [14, 26, 85], ⟨37, true, (16617/50000)⟩⟩, ⟨.polynomial 28, [29, 5, 6], ⟨239, true, (435021/1000000)⟩⟩, ⟨.polynomial 29, [96, 95, 5], ⟨245, true, (383043/1000000)⟩⟩, ⟨.polynomial 30, [5, 14, 83], ⟨125, true, (178039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 89, 30, 18, 24, 95, 33], ⟨468, true, (14581/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [62, 90, 31, 19, 27, 63, 12], ⟨689, true, (5541/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 87, 104, 12, 25, 88, 85], ⟨579, true, (119203/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (119203/1000000)⟩, ⟨689, true, (5541/25000)⟩, ⟨468, true, (14581/100000)⟩, ⟨125, true, (178039/500000)⟩, ⟨245, true, (383043/1000000)⟩, ⟨239, true, (435021/1000000)⟩, ⟨37, true, (16617/50000)⟩, ⟨13, true, (18059/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨579, true, (119203/1000000)⟩, ⟨689, true, (5541/25000)⟩, ⟨468, true, (14581/100000)⟩, ⟨125, true, (178039/500000)⟩, ⟨245, true, (383043/1000000)⟩, ⟨239, true, (435021/1000000)⟩, ⟨37, true, (16617/50000)⟩, ⟨13, true, (18059/50000)⟩, ⟨678, true, (5367/50000)⟩, ⟨257, true, (68747/500000)⟩, ⟨456, true, (197043/1000000)⟩, ⟨369, true, (84491/500000)⟩, ⟨589, true, (7677/62500)⟩, ⟨489, true, (60517/500000)⟩, ⟨356, true, (22631/125000)⟩, ⟨126, true, (142283/1000000)⟩, ⟨146, true, (163207/500000)⟩, ⟨69, true, (315029/1000000)⟩, ⟨48, true, (165291/500000)⟩, ⟨124, true, (27991/40000)⟩, ⟨45, true, (100649/500000)⟩, ⟨67, true, (129029/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (58063861/125500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 19, 20, 22, 25, 27, 28, 30, 33, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [35, 46, 64, 65, 71, 59, 15], ⟨267, true, (12493/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 47, 65, 66, 68, 11, 17], ⟨467, true, (140551/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [34, 43, 64, 23, 70, 13], ⟨379, true, (84661/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [35, 44, 65, 24, 23, 13, 51], ⟨457, true, (67331/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [36, 45, 66, 25, 22, 6, 17], ⟨478, true, (167009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [36, 6, 22, 68, 79, 66, 10], ⟨236, true, (129289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 20, 65, 0, 78, 13, 72], ⟨16, true, (79029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [37, 21, 66, 1, 29, 13, 72], ⟨67, true, (12923/100000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (12923/100000)⟩, ⟨16, true, (79029/500000)⟩, ⟨236, true, (129289/1000000)⟩, ⟨478, true, (167009/1000000)⟩, ⟨457, true, (67331/500000)⟩, ⟨379, true, (84661/500000)⟩, ⟨467, true, (140551/1000000)⟩, ⟨267, true, (12493/125000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 18, 67, 68, 27, 11], ⟨126, true, (14231/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [32, 53, 7, 56, 28, 0], ⟨127, true, (31397/250000)⟩⟩, ⟨.polynomial 33, [18, 51], ⟨89, true, (70719/100000)⟩⟩, ⟨.polynomial 34, [10, 55], ⟨124, true, (349897/500000)⟩⟩, ⟨.polynomial 35, [79, 75, 14], ⟨48, true, (33181/100000)⟩⟩, ⟨.polynomial 36, [78, 75, 13], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 37, [6, 76, 55], ⟨69, true, (31523/100000)⟩⟩, ⟨.polynomial 38, [24, 5, 61], ⟨125, true, (178041/500000)⟩⟩]
def state21 : List Endpoint := [⟨125, true, (178041/500000)⟩, ⟨69, true, (31523/100000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (33181/100000)⟩, ⟨124, true, (349897/500000)⟩, ⟨89, true, (70719/100000)⟩, ⟨127, true, (31397/250000)⟩, ⟨126, true, (14231/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [68, 13, 58], ⟨139, true, (177661/500000)⟩⟩, ⟨.polynomial 40, [64, 15, 61], ⟨146, true, (326551/1000000)⟩⟩, ⟨.polynomial 1, [87, 3, 86, 81, 49], ⟨36, true, (55167/500000)⟩⟩, ⟨.polynomial 2, [7, 78, 79, 3, 47], ⟨126, true, (142313/1000000)⟩⟩, ⟨.polynomial 4, [90, 73, 1, 75, 59], ⟨356, true, (181067/1000000)⟩⟩, ⟨.polynomial 7, [9, 65, 1, 68, 44], ⟨127, true, (125591/1000000)⟩⟩, ⟨.polynomial 9, [9, 34, 11, 71, 56], ⟨489, true, (24307/200000)⟩⟩, ⟨.polynomial 10, [91, 71, 9, 79, 59], ⟨359, true, (172701/1000000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (172701/1000000)⟩, ⟨489, true, (24307/200000)⟩, ⟨127, true, (125591/1000000)⟩, ⟨356, true, (181067/1000000)⟩, ⟨126, true, (142313/1000000)⟩, ⟨36, true, (55167/500000)⟩, ⟨146, true, (326551/1000000)⟩, ⟨139, true, (177661/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [10, 1, 13, 72, 60], ⟨589, true, (15383/125000)⟩⟩, ⟨.polynomial 14, [87, 26, 14, 66, 57], ⟨789, true, (91121/500000)⟩⟩, ⟨.polynomial 15, [30, 90, 76, 48, 14, 91, 53], ⟨47, true, (69899/500000)⟩⟩, ⟨.polynomial 16, [80, 16, 70, 96, 10, 90, 60], ⟨369, true, (42259/250000)⟩⟩, ⟨.polynomial 17, [4, 99, 14, 22, 96, 87, 68], ⟨269, true, (6849/50000)⟩⟩, ⟨.polynomial 19, [33, 82, 88, 87, 89, 84, 58], ⟨456, true, (12317/62500)⟩⟩, ⟨.polynomial 22, [103, 76, 18, 95, 102, 26, 67], ⟨257, true, (1719/12500)⟩⟩, ⟨.polynomial 23, [100, 72, 56, 23, 20, 82, 69], ⟨678, true, (107409/1000000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (107409/1000000)⟩, ⟨257, true, (1719/12500)⟩, ⟨456, true, (12317/62500)⟩, ⟨269, true, (6849/50000)⟩, ⟨369, true, (42259/250000)⟩, ⟨47, true, (69899/500000)⟩, ⟨789, true, (91121/500000)⟩, ⟨589, true, (15383/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨678, true, (107409/1000000)⟩, ⟨257, true, (1719/12500)⟩, ⟨456, true, (12317/62500)⟩, ⟨269, true, (6849/50000)⟩, ⟨369, true, (42259/250000)⟩, ⟨47, true, (69899/500000)⟩, ⟨789, true, (91121/500000)⟩, ⟨589, true, (15383/125000)⟩, ⟨489, true, (24307/200000)⟩, ⟨127, true, (125591/1000000)⟩, ⟨356, true, (181067/1000000)⟩, ⟨126, true, (142313/1000000)⟩, ⟨36, true, (55167/500000)⟩, ⟨146, true, (326551/1000000)⟩, ⟨69, true, (31523/100000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (33181/100000)⟩, ⟨124, true, (349897/500000)⟩, ⟨89, true, (70719/100000)⟩, ⟨67, true, (12923/100000)⟩, ⟨16, true, (79029/500000)⟩, ⟨236, true, (129289/1000000)⟩, ⟨478, true, (167009/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 27, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [12, 20, 53], ⟨13, true, (22587/62500)⟩⟩, ⟨.polynomial 25, [13, 20, 52], ⟨37, true, (83141/250000)⟩⟩, ⟨.polynomial 28, [23, 5, 6], ⟨239, true, (87061/200000)⟩⟩, ⟨.polynomial 29, [62, 61, 5], ⟨245, true, (11971/31250)⟩⟩, ⟨.polynomial 30, [5, 13, 50], ⟨125, true, (356111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 56, 24, 17, 21, 62, 27], ⟨468, true, (146319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 57, 25, 18, 24, 32, 12], ⟨689, true, (27717/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [44, 54, 70, 12, 22, 55, 52], ⟨579, true, (14901/125000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (14901/125000)⟩, ⟨689, true, (27717/125000)⟩, ⟨468, true, (146319/1000000)⟩, ⟨125, true, (356111/1000000)⟩, ⟨245, true, (11971/31250)⟩, ⟨239, true, (87061/200000)⟩, ⟨37, true, (83141/250000)⟩, ⟨13, true, (22587/62500)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 54, 71, 72, 78, 66, 19], ⟨267, true, (24987/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 55, 72, 73, 75, 11, 22], ⟨467, true, (70287/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 51, 71, 29, 77, 14], ⟨379, true, (169333/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [43, 52, 72, 30, 27, 5, 19], ⟨478, true, (33531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [43, 5, 26, 74, 84, 72, 9], ⟨236, true, (3233/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 23, 71, 0, 84, 12, 78], ⟨16, true, (39523/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 24, 72, 1, 37, 12, 78], ⟨67, true, (64629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 17, 73, 74, 32, 10], ⟨126, true, (142317/1000000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (142317/1000000)⟩, ⟨67, true, (64629/500000)⟩, ⟨16, true, (39523/250000)⟩, ⟨236, true, (3233/25000)⟩, ⟨478, true, (33531/200000)⟩, ⟨379, true, (169333/1000000)⟩, ⟨467, true, (70287/500000)⟩, ⟨267, true, (24987/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [40, 60, 6, 63, 33, 0], ⟨127, true, (15699/125000)⟩⟩, ⟨.polynomial 33, [17, 58], ⟨89, true, (707259/1000000)⟩⟩, ⟨.polynomial 34, [9, 62], ⟨124, true, (349899/500000)⟩⟩, ⟨.polynomial 35, [85, 81, 13], ⟨48, true, (332319/1000000)⟩⟩, ⟨.polynomial 36, [84, 81, 12], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 37, [6, 82, 62], ⟨69, true, (157629/500000)⟩⟩, ⟨.polynomial 38, [23, 5, 68], ⟨125, true, (22257/62500)⟩⟩, ⟨.polynomial 39, [75, 12, 65], ⟨139, true, (355333/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (355333/1000000)⟩, ⟨125, true, (22257/62500)⟩, ⟨69, true, (157629/500000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (332319/1000000)⟩, ⟨124, true, (349899/500000)⟩, ⟨89, true, (707259/1000000)⟩, ⟨127, true, (15699/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨139, true, (355333/1000000)⟩, ⟨125, true, (22257/62500)⟩, ⟨69, true, (157629/500000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (332319/1000000)⟩, ⟨124, true, (349899/500000)⟩, ⟨89, true, (707259/1000000)⟩, ⟨67, true, (64629/500000)⟩, ⟨16, true, (39523/250000)⟩, ⟨236, true, (3233/25000)⟩, ⟨478, true, (33531/200000)⟩, ⟨689, true, (27717/125000)⟩, ⟨245, true, (11971/31250)⟩, ⟨589, true, (15383/125000)⟩, ⟨27, true, (6037/50000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (651289169/787512500)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 17, 20, 31, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [58, 2, 57, 52, 21], ⟨36, true, (110337/1000000)⟩⟩, ⟨.polynomial 2, [6, 49, 50, 2, 20], ⟨126, true, (71159/500000)⟩⟩, ⟨.polynomial 4, [61, 45, 1, 47, 31], ⟨356, true, (181069/1000000)⟩⟩, ⟨.polynomial 9, [7, 16, 9, 42, 27], ⟨489, true, (60851/500000)⟩⟩, ⟨.polynomial 10, [61, 42, 7, 50, 30], ⟨359, true, (86351/500000)⟩⟩, ⟨.polynomial 13, [8, 1, 11, 43, 31], ⟨589, true, (123133/1000000)⟩⟩, ⟨.polynomial 14, [57, 17, 12, 37, 28], ⟨789, true, (91137/500000)⟩⟩, ⟨.polynomial 15, [19, 60, 47, 21, 12, 61, 25], ⟨47, true, (139801/1000000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (139801/1000000)⟩, ⟨789, true, (91137/500000)⟩, ⟨589, true, (123133/1000000)⟩, ⟨359, true, (86351/500000)⟩, ⟨489, true, (60851/500000)⟩, ⟨356, true, (181069/1000000)⟩, ⟨126, true, (71159/500000)⟩, ⟨36, true, (110337/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [51, 14, 41, 66, 8, 60, 31], ⟨369, true, (84523/500000)⟩⟩, ⟨.polynomial 17, [4, 69, 12, 18, 66, 57, 39], ⟨269, true, (4281/31250)⟩⟩, ⟨.polynomial 23, [68, 41, 26, 17, 16, 51, 38], ⟨678, true, (107421/1000000)⟩⟩, ⟨.polynomial 24, [10, 19, 54], ⟨13, true, (361429/1000000)⟩⟩, ⟨.polynomial 25, [11, 19, 53], ⟨37, true, (66519/200000)⟩⟩, ⟨.polynomial 28, [22, 3, 4], ⟨239, true, (217679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 55, 21, 13, 18, 61, 24], ⟨468, true, (146527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [30, 56, 22, 14, 21, 31, 8], ⟨689, true, (110877/500000)⟩⟩]
def state28 : List Endpoint := [⟨689, true, (110877/500000)⟩, ⟨468, true, (146527/1000000)⟩, ⟨239, true, (217679/500000)⟩, ⟨37, true, (66519/200000)⟩, ⟨13, true, (361429/1000000)⟩, ⟨678, true, (107421/1000000)⟩, ⟨269, true, (4281/31250)⟩, ⟨369, true, (84523/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 53, 69, 8, 19, 54, 51], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 53, 70, 71, 77, 65, 15], ⟨267, true, (99949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [40, 49, 69, 25, 75, 9], ⟨379, true, (33867/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [41, 50, 70, 26, 23, 4, 15], ⟨478, true, (167897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [41, 4, 22, 72, 82, 70, 6], ⟨236, true, (5173/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [41, 18, 69, 0, 82, 9, 76], ⟨16, true, (79049/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [42, 19, 70, 1, 36, 9, 76], ⟨67, true, (64631/500000)⟩⟩, ⟨.polynomial 33, [12, 54], ⟨89, true, (707271/1000000)⟩⟩]
def state29 : List Endpoint := [⟨89, true, (707271/1000000)⟩, ⟨67, true, (64631/500000)⟩, ⟨16, true, (79049/500000)⟩, ⟨236, true, (5173/40000)⟩, ⟨478, true, (167897/1000000)⟩, ⟨379, true, (33867/200000)⟩, ⟨267, true, (99949/1000000)⟩, ⟨579, true, (119209/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨89, true, (707271/1000000)⟩, ⟨67, true, (64631/500000)⟩, ⟨16, true, (79049/500000)⟩, ⟨236, true, (5173/40000)⟩, ⟨478, true, (167897/1000000)⟩, ⟨379, true, (33867/200000)⟩, ⟨267, true, (99949/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨689, true, (110877/500000)⟩, ⟨468, true, (146527/1000000)⟩, ⟨589, true, (123133/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52658471271/63001000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (65634225889439/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (6428541543771107/63001000000000000)⟩, ⟨35, true, (3931747833/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 38, 39, 40, 41, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [6, 27], ⟨124, true, (699799/1000000)⟩⟩, ⟨.polynomial 35, [45, 42, 10], ⟨48, true, (332527/1000000)⟩⟩, ⟨.polynomial 36, [44, 42, 9], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 37, [4, 43, 27], ⟨69, true, (157631/500000)⟩⟩, ⟨.polynomial 39, [36, 9, 29], ⟨139, true, (71067/200000)⟩⟩, ⟨.polynomial 1, [51, 1, 50, 46, 21], ⟨36, true, (55169/500000)⟩⟩, ⟨.polynomial 4, [53, 39, 0, 41, 28], ⟨356, true, (18107/100000)⟩⟩, ⟨.polynomial 9, [5, 17, 7, 37, 26], ⟨489, true, (121759/1000000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (121759/1000000)⟩, ⟨356, true, (18107/100000)⟩, ⟨36, true, (55169/500000)⟩, ⟨139, true, (71067/200000)⟩, ⟨69, true, (157631/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨48, true, (332527/1000000)⟩, ⟨124, true, (699799/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 10, [53, 37, 5, 44, 28], ⟨359, true, (172703/1000000)⟩⟩, ⟨.polynomial 13, [6, 1, 9, 38, 29], ⟨589, true, (24631/200000)⟩⟩, ⟨.polynomial 14, [50, 18, 10, 34, 27], ⟨789, true, (4557/25000)⟩⟩, ⟨.polynomial 16, [44, 11, 37, 57, 6, 52, 29], ⟨369, true, (21131/125000)⟩⟩, ⟨.polynomial 17, [3, 60, 9, 15, 57, 50, 35], ⟨269, true, (68497/500000)⟩⟩, ⟨.polynomial 23, [59, 37, 26, 14, 13, 44, 34], ⟨678, true, (107423/1000000)⟩⟩, ⟨.polynomial 24, [8, 16, 47], ⟨13, true, (90359/250000)⟩⟩, ⟨.polynomial 25, [9, 16, 46], ⟨37, true, (1663/5000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (1663/5000)⟩, ⟨13, true, (90359/250000)⟩, ⟨678, true, (107423/1000000)⟩, ⟨269, true, (68497/500000)⟩, ⟨369, true, (21131/125000)⟩, ⟨789, true, (4557/25000)⟩, ⟨589, true, (24631/200000)⟩, ⟨359, true, (172703/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [19, 3, 4], ⟨239, true, (435367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 48, 18, 11, 15, 54, 21], ⟨468, true, (9163/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [30, 49, 19, 12, 18, 31, 7], ⟨689, true, (221757/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [36, 43, 59, 20, 17, 1, 11], ⟨478, true, (41997/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [37, 44, 60, 21, 20, 1], ⟨789, true, (182281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [37, 2, 17, 62, 71, 60, 4], ⟨236, true, (64663/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 15, 60, 0, 71, 7, 65], ⟨16, true, (158099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 16, 61, 1, 34, 7, 65], ⟨67, true, (129263/1000000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (129263/1000000)⟩, ⟨16, true, (158099/1000000)⟩, ⟨236, true, (64663/500000)⟩, ⟨789, true, (182281/1000000)⟩, ⟨478, true, (41997/250000)⟩, ⟨689, true, (221757/1000000)⟩, ⟨468, true, (9163/62500)⟩, ⟨239, true, (435367/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨67, true, (129263/1000000)⟩, ⟨16, true, (158099/1000000)⟩, ⟨236, true, (64663/500000)⟩, ⟨789, true, (182281/1000000)⟩, ⟨478, true, (41997/250000)⟩, ⟨468, true, (9163/62500)⟩, ⟨678, true, (107423/1000000)⟩, ⟨269, true, (68497/500000)⟩, ⟨369, true, (21131/125000)⟩, ⟨589, true, (24631/200000)⟩, ⟨356, true, (18107/100000)⟩, ⟨36, true, (55169/500000)⟩, ⟨124, true, (699799/1000000)⟩, ⟨37, false, (284841/500000)⟩, ⟨389, true, (27599/250000)⟩, ⟨359, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 10, 11, 12, 14, 17, 18, 23, 36, 37, 38, 40, 41, 43, 47, 48, 50, 52, 54, 55, 57, 58, 61, 62, 64, 65, 68] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [6, 20], ⟨89, true, (707273/1000000)⟩⟩, ⟨.polynomial 41, [12, 2, 26], ⟨13, true, (361437/1000000)⟩⟩, ⟨.polynomial 35, [33, 32, 7], ⟨48, true, (5197/15625)⟩⟩, ⟨.polynomial 37, [3, 32, 23], ⟨69, true, (315263/1000000)⟩⟩, ⟨.polynomial 42, [6, 32, 14], ⟨235, true, (100849/250000)⟩⟩, ⟨.polynomial 43, [7, 12, 13], ⟨239, true, (54421/125000)⟩⟩, ⟨.polynomial 9, [3, 15, 5, 29, 24], ⟨489, true, (121779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [20, 31, 7, 18, 4, 34, 11], ⟨468, true, (146639/1000000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (146639/1000000)⟩, ⟨489, true, (121779/1000000)⟩, ⟨239, true, (54421/125000)⟩, ⟨235, true, (100849/250000)⟩, ⟨69, true, (315263/1000000)⟩, ⟨48, true, (5197/15625)⟩, ⟨13, true, (361437/1000000)⟩, ⟨89, true, (707273/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [21, 32, 8, 19, 7, 22, 11], ⟨689, true, (110879/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [26, 29, 38, 9, 6, 1, 2], ⟨478, true, (84011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, true⟩, [26, 1, 6, 40, 29, 36, 25], ⟨356, false, (128669/250000)⟩⟩, ⟨.polynomial 35, [42, 41, 3], ⟨48, true, (332639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 36, 12, 23, 0, 39, 2], ⟨468, true, (146651/1000000)⟩⟩, ⟨.polynomial 35, [44, 43, 0], ⟨48, true, (332651/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (332651/1000000)⟩, ⟨468, true, (146651/1000000)⟩, ⟨48, true, (332639/1000000)⟩, ⟨356, false, (128669/250000)⟩, ⟨478, true, (84011/500000)⟩, ⟨689, true, (110879/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-361437/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-332651/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-100849/250000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-54421/125000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-699799/1000000),[])]
namespace CoordinateRelation5
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation5
def factor5 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation6
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation6
def factor6 : Polynomial := [((128669/250000),[4, 13]), ((48773/62500),[2, 13]), ((-128669/250000),[12]), ((-48773/62500),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (361437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((361437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (332651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((332651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (100849/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((100849/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (54421/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((54421/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (699799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((699799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation5.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation5.rel.index facts true).getD [] = (CoordinateRelation5.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.rel.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (128669/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((128669/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((31/251),(7252/15625)), ((31/251),(441127/1000000)), ((717351/1000000),(220/251)), ((227447/500000),(220/251)), ((529671/1000000),(220/251)), ((56033/100000),(220/251)), ((10899/31250),(110777/200000)), ((43301/200000),(19871/50000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(135961/250000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]

def box0 : Box := [((31/251),(7252/15625)), ((31/251),(441127/1000000)), ((717351/1000000),(220/251)), ((227447/500000),(220/251)), ((529671/1000000),(220/251)), ((56033/100000),(220/251)), ((10899/31250),(110777/200000)), ((43301/200000),(413333/1000000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(135961/250000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(7252/15625)⟩, ⟨0,5,true,(8373/15625)⟩, ⟨1,3,true,(227447/500000)⟩, ⟨1,11,false,(135961/250000)⟩, ⟨2,1,false,(473099/1000000)⟩, ⟨3,1,false,(441127/1000000)⟩, ⟨4,5,true,(56033/100000)⟩, ⟨5,6,true,(10899/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,7,false,(19871/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_bounds p hbox hs hstate34


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,2) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13912118089/196093750000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6619249968249/62750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4332477453/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((741891998171/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11155888574953/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-13887221/156250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5225529057/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-199295576499/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8396453698141/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1373565078171/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14876332119/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-608327282391113/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb19 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨369, false, (22707253653729/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (4139351/7843750)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨68, false, (3437621/12550000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (3887062317/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (812677812/984390625)⟩, ⟨24, false, (79176992453/122558593750)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1439779159/12600200000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11744691/25100000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8812419840893/25100000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (171712813/984390625)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,9) false (22707253653729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((22707253653729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (4139351/7843750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((4139351/7843750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51832409187/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51832409187/63001000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (3437621/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((3437621/12550000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26320734893/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26320734893/31500500000))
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
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (3887062317/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((3887062317/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (812677812/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((812677812/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (79176992453/122558593750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((79176992453/122558593750))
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
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1439779159/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1439779159/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138765501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (32912599598037/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-32912599598037/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (11744691/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-11744691/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8812419840893/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8812419840893/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (171712813/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-171712813/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (25131651109079/246097656250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-25131651109079/246097656250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (1969510803/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-1969510803/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (1,[56, 239]), (-1,[26, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 4 5 1 0 2 true (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [49, 46, 33], ⟨245, true, (150133/500000)⟩⟩, ⟨.polynomial 1, [67, 56, 66, 57, 10], ⟨36, true, (53071/500000)⟩⟩, ⟨.polynomial 2, [52, 48, 51, 49, 7], ⟨126, true, (7043/50000)⟩⟩, ⟨.polynomial 3, [69, 45, 68, 46, 24], ⟨389, true, (110619/1000000)⟩⟩, ⟨.polynomial 4, [71, 43, 2, 45, 23], ⟨356, true, (177719/1000000)⟩⟩, ⟨.polynomial 5, [3, 42, 70, 44, 24], ⟨369, true, (71331/500000)⟩⟩, ⟨.polynomial 6, [47, 41, 46, 45, 8], ⟨138, true, (14227/125000)⟩⟩, ⟨.polynomial 7, [5, 32, 62, 46, 7], ⟨16, true, (12283/100000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (12283/100000)⟩, ⟨138, true, (14227/125000)⟩, ⟨369, true, (71331/500000)⟩, ⟨356, true, (177719/1000000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨126, true, (7043/50000)⟩, ⟨36, true, (53071/500000)⟩, ⟨245, true, (150133/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 35, 61, 40, 21], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [74, 40, 68, 51, 24], ⟨359, true, (16481/100000)⟩⟩, ⟨.polynomial 10, [75, 33, 64, 4, 20], ⟨379, true, (82079/500000)⟩⟩, ⟨.polynomial 11, [66, 7, 64, 5, 28], ⟨689, true, (31163/200000)⟩⟩, ⟨.polynomial 12, [71, 3, 65, 43, 27], ⟨589, true, (22343/200000)⟩⟩, ⟨.polynomial 13, [67, 1, 66, 36, 23], ⟨789, true, (166739/1000000)⟩⟩, ⟨.polynomial 14, [13, 72, 48, 82, 64, 74, 17], ⟨47, true, (7897/62500)⟩⟩, ⟨.polynomial 15, [54, 68, 40, 81, 52, 71, 27], ⟨369, true, (158011/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (158011/1000000)⟩, ⟨47, true, (7897/62500)⟩, ⟨789, true, (166739/1000000)⟩, ⟨589, true, (22343/200000)⟩, ⟨689, true, (31163/200000)⟩, ⟨379, true, (82079/500000)⟩, ⟨359, true, (16481/100000)⟩, ⟨489, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [6, 85, 75, 68, 81, 62, 36], ⟨269, true, (60363/500000)⟩⟩, ⟨.polynomial 17, [80, 10, 73, 61, 79, 56, 36], ⟨468, true, (60643/500000)⟩⟩, ⟨.polynomial 18, [17, 57, 64, 62, 67, 59, 25], ⟨456, true, (46537/250000)⟩⟩, ⟨.polynomial 19, [68, 57, 64, 63, 67, 58, 26], ⟨467, true, (118353/1000000)⟩⟩, ⟨.polynomial 20, [91, 4, 66, 85, 89, 10, 26], ⟨56, true, (142513/1000000)⟩⟩, ⟨.polynomial 21, [87, 44, 17, 78, 74, 57, 38], ⟨678, true, (101173/1000000)⟩⟩, ⟨.polynomial 22, [20, 14, 61], ⟨13, true, (80493/250000)⟩⟩, ⟨.polynomial 23, [21, 80, 59], ⟨37, true, (146071/500000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (146071/500000)⟩, ⟨13, true, (80493/250000)⟩, ⟨678, true, (101173/1000000)⟩, ⟨56, true, (142513/1000000)⟩, ⟨467, true, (118353/1000000)⟩, ⟨456, true, (46537/250000)⟩, ⟨468, true, (60643/500000)⟩, ⟨269, true, (60363/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [41, 78, 13], ⟨37, false, (57633/100000)⟩⟩, ⟨.polynomial 25, [88, 81, 7], ⟨48, true, (153643/500000)⟩⟩, ⟨.polynomial 26, [78, 9, 10], ⟨239, true, (371737/1000000)⟩⟩, ⟨.polynomial 27, [76, 73, 8], ⟨245, true, (93037/250000)⟩⟩, ⟨.polynomial 28, [58, 8, 54], ⟨146, true, (304353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 24, 8, 27, 3, 72, 61], ⟨468, true, (2132/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [5, 66, 87, 28, 83, 26, 16], ⟨689, true, (53773/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 61, 89, 16, 90, 62, 59], ⟨579, true, (28993/250000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨689, true, (53773/250000)⟩, ⟨468, true, (2132/15625)⟩, ⟨146, true, (304353/1000000)⟩, ⟨245, true, (93037/250000)⟩, ⟨239, true, (371737/1000000)⟩, ⟨48, true, (153643/500000)⟩, ⟨37, false, (57633/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨689, true, (53773/250000)⟩, ⟨468, true, (2132/15625)⟩, ⟨146, true, (304353/1000000)⟩, ⟨245, true, (93037/250000)⟩, ⟨239, true, (371737/1000000)⟩, ⟨37, true, (146071/500000)⟩, ⟨13, true, (80493/250000)⟩, ⟨678, true, (101173/1000000)⟩, ⟨456, true, (46537/250000)⟩, ⟨369, true, (158011/1000000)⟩, ⟨589, true, (22343/200000)⟩, ⟨356, true, (177719/1000000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨126, true, (7043/50000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨68, false, (3437621/12550000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (3887062317/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (79176992453/122558593750)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11744691/25100000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8812419840893/25100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (171712813/984390625)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 16, 19, 27, 28, 29, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 83, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [26, 39, 60, 61, 69, 52, 14], ⟨267, true, (3117/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [27, 40, 61, 62, 64, 10, 4], ⟨467, true, (135907/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [24, 36, 58, 61, 32, 31], ⟨37, false, (113389/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [25, 37, 59, 62, 26, 24], ⟨78, false, (586291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [26, 38, 60, 63, 69, 14], ⟨379, true, (167169/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [27, 39, 61, 64, 69, 14, 46], ⟨457, true, (63627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [27, 7, 63, 64, 78, 61, 11], ⟨236, true, (4903/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [27, 19, 59, 0, 77, 14, 69], ⟨16, true, (151557/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (151557/1000000)⟩, ⟨236, true, (4903/40000)⟩, ⟨457, true, (63627/500000)⟩, ⟨379, true, (167169/1000000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨467, true, (135907/1000000)⟩, ⟨267, true, (3117/31250)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [28, 20, 60, 1, 76, 14, 69], ⟨67, true, (23519/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [27, 18, 61, 63, 26, 52], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 47, 8, 50, 81, 80, 79], ⟨27, true, (6037/50000)⟩⟩, ⟨.polynomial 29, [15, 44], ⟨45, true, (50089/250000)⟩⟩, ⟨.polynomial 30, [20, 46], ⟨89, true, (701023/1000000)⟩⟩, ⟨.polynomial 31, [12, 50], ⟨124, true, (349797/500000)⟩⟩, ⟨.polynomial 32, [77, 72, 16], ⟨48, true, (20153/62500)⟩⟩, ⟨.polynomial 33, [76, 71, 15], ⟨59, true, (75493/250000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (75493/250000)⟩, ⟨48, true, (20153/62500)⟩, ⟨124, true, (349797/500000)⟩, ⟨89, true, (701023/1000000)⟩, ⟨45, true, (50089/250000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨67, true, (23519/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [7, 72, 50], ⟨69, true, (60719/200000)⟩⟩, ⟨.polynomial 35, [10, 16, 61], ⟨237, true, (315319/1000000)⟩⟩, ⟨.polynomial 36, [63, 13, 53], ⟨139, true, (353169/1000000)⟩⟩, ⟨.polynomial 37, [59, 17, 56], ⟨146, true, (321907/1000000)⟩⟩, ⟨.polynomial 1, [86, 3, 85, 78, 41], ⟨36, true, (6813/62500)⟩⟩, ⟨.polynomial 2, [7, 73, 75, 74, 39], ⟨126, true, (70807/500000)⟩⟩, ⟨.polynomial 4, [89, 68, 1, 70, 53], ⟨356, true, (4503/25000)⟩⟩, ⟨.polynomial 38, [9, 60, 1, 63, 13], ⟨127, true, (125457/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (125457/1000000)⟩, ⟨356, true, (4503/25000)⟩, ⟨126, true, (70807/500000)⟩, ⟨36, true, (6813/62500)⟩, ⟨146, true, (321907/1000000)⟩, ⟨139, true, (353169/1000000)⟩, ⟨237, true, (315319/1000000)⟩, ⟨69, true, (60719/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 8, [9, 35, 11, 66, 49], ⟨489, true, (115479/1000000)⟩⟩, ⟨.polynomial 12, [9, 0, 12, 66, 52], ⟨589, true, (119759/1000000)⟩⟩, ⟨.polynomial 13, [82, 27, 13, 60, 48], ⟨789, true, (179747/1000000)⟩⟩, ⟨.polynomial 14, [31, 87, 70, 16, 13, 88, 43], ⟨47, true, (69637/500000)⟩⟩, ⟨.polynomial 15, [74, 15, 64, 94, 9, 86, 52], ⟨369, true, (168039/1000000)⟩⟩, ⟨.polynomial 18, [33, 75, 81, 80, 83, 77, 48], ⟨456, true, (196277/1000000)⟩⟩, ⟨.polynomial 39, [101, 69, 16, 91, 100, 24, 58], ⟨257, true, (136581/1000000)⟩⟩, ⟨.polynomial 21, [97, 65, 44, 22, 18, 75, 60], ⟨678, true, (105221/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (105221/1000000)⟩, ⟨257, true, (136581/1000000)⟩, ⟨456, true, (196277/1000000)⟩, ⟨369, true, (168039/1000000)⟩, ⟨47, true, (69637/500000)⟩, ⟨789, true, (179747/1000000)⟩, ⟨589, true, (119759/1000000)⟩, ⟨489, true, (115479/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [11, 24, 78], ⟨13, true, (70713/200000)⟩⟩, ⟨.polynomial 23, [12, 24, 77], ⟨37, true, (319603/1000000)⟩⟩, ⟨.polynomial 27, [88, 86, 4], ⟨245, true, (382277/1000000)⟩⟩, ⟨.polynomial 40, [4, 11, 74], ⟨125, true, (177519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [33, 80, 27, 15, 23, 49, 9], ⟨689, true, (110379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [66, 8, 20, 16, 22, 87, 12], ⟨468, true, (71099/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 78, 98, 10, 22, 79, 76], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 78, 99, 100, 108, 91, 17], ⟨267, true, (1997/20000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (1997/20000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (71099/500000)⟩, ⟨689, true, (110379/500000)⟩, ⟨125, true, (177519/500000)⟩, ⟨245, true, (382277/1000000)⟩, ⟨37, true, (319603/1000000)⟩, ⟨13, true, (70713/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (1997/20000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (71099/500000)⟩, ⟨689, true, (110379/500000)⟩, ⟨125, true, (177519/500000)⟩, ⟨245, true, (382277/1000000)⟩, ⟨37, true, (319603/1000000)⟩, ⟨13, true, (70713/200000)⟩, ⟨678, true, (105221/1000000)⟩, ⟨257, true, (136581/1000000)⟩, ⟨456, true, (196277/1000000)⟩, ⟨369, true, (168039/1000000)⟩, ⟨589, true, (119759/1000000)⟩, ⟨489, true, (115479/1000000)⟩, ⟨356, true, (4503/25000)⟩, ⟨146, true, (321907/1000000)⟩, ⟨237, true, (315319/1000000)⟩, ⟨48, true, (20153/62500)⟩, ⟨124, true, (349797/500000)⟩, ⟨45, true, (50089/250000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨67, true, (23519/200000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (79176992453/122558593750)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11744691/25100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 22, 25, 26, 28, 29, 30, 31, 36, 37, 53, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 47, 65, 66, 68, 10, 15], ⟨467, true, (4369/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 43, 64, 23, 70, 12], ⟨379, true, (169137/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 44, 65, 24, 21, 12, 51], ⟨457, true, (134327/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [35, 45, 66, 25, 20, 5, 16], ⟨478, true, (16133/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [27, 12, 68, 26, 79, 20, 66], ⟨236, true, (25653/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [35, 19, 65, 0, 78, 12, 72], ⟨16, true, (31373/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [36, 20, 66, 1, 26, 12, 72], ⟨67, true, (63811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [35, 17, 67, 68, 25, 11], ⟨126, true, (71073/500000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (71073/500000)⟩, ⟨67, true, (63811/500000)⟩, ⟨16, true, (31373/200000)⟩, ⟨236, true, (25653/200000)⟩, ⟨478, true, (16133/100000)⟩, ⟨457, true, (134327/1000000)⟩, ⟨379, true, (169137/1000000)⟩, ⟨467, true, (4369/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [29, 53, 7, 56, 26, 0], ⟨127, true, (3923/31250)⟩⟩, ⟨.polynomial 29, [14, 50], ⟨45, true, (205809/1000000)⟩⟩, ⟨.polynomial 30, [18, 52], ⟨89, true, (705071/1000000)⟩⟩, ⟨.polynomial 31, [11, 56], ⟨124, true, (6997/10000)⟩⟩, ⟨.polynomial 32, [80, 76, 14], ⟨48, true, (164099/500000)⟩⟩, ⟨.polynomial 33, [79, 76, 14], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 34, [7, 77, 56], ⟨69, true, (156811/500000)⟩⟩, ⟨.polynomial 35, [10, 15, 67], ⟨237, true, (64223/200000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (64223/200000)⟩, ⟨69, true, (156811/500000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (164099/500000)⟩, ⟨124, true, (6997/10000)⟩, ⟨89, true, (705071/1000000)⟩, ⟨45, true, (205809/1000000)⟩, ⟨127, true, (3923/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 41, [25, 7, 63], ⟨125, true, (355117/1000000)⟩⟩, ⟨.polynomial 36, [70, 15, 60], ⟨139, true, (355137/1000000)⟩⟩, ⟨.polynomial 37, [66, 17, 63], ⟨146, true, (20363/62500)⟩⟩, ⟨.polynomial 1, [89, 4, 88, 83, 50], ⟨36, true, (3443/31250)⟩⟩, ⟨.polynomial 2, [8, 80, 81, 3, 48], ⟨126, true, (14217/100000)⟩⟩, ⟨.polynomial 4, [92, 75, 1, 77, 60], ⟨356, true, (181099/1000000)⟩⟩, ⟨.polynomial 38, [10, 67, 1, 70, 43], ⟨127, true, (31389/250000)⟩⟩, ⟨.polynomial 8, [10, 35, 12, 73, 57], ⟨489, true, (59827/500000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (59827/500000)⟩, ⟨127, true, (31389/250000)⟩, ⟨356, true, (181099/1000000)⟩, ⟨126, true, (14217/100000)⟩, ⟨36, true, (3443/31250)⟩, ⟨146, true, (20363/62500)⟩, ⟨139, true, (355137/1000000)⟩, ⟨125, true, (355117/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [10, 0, 13, 73, 60], ⟨589, true, (30531/250000)⟩⟩, ⟨.polynomial 13, [88, 28, 14, 67, 57], ⟨789, true, (181653/1000000)⟩⟩, ⟨.polynomial 14, [31, 91, 77, 46, 14, 92, 53], ⟨47, true, (140431/1000000)⟩⟩, ⟨.polynomial 15, [81, 16, 71, 97, 9, 91, 60], ⟨369, true, (84391/500000)⟩⟩, ⟨.polynomial 18, [33, 82, 88, 87, 89, 84, 57], ⟨456, true, (24713/125000)⟩⟩, ⟨.polynomial 39, [103, 76, 17, 95, 102, 26, 66], ⟨257, true, (137467/1000000)⟩⟩, ⟨.polynomial 21, [100, 72, 55, 23, 19, 82, 68], ⟨678, true, (107003/1000000)⟩⟩, ⟨.polynomial 22, [11, 25, 85], ⟨13, true, (360041/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (360041/1000000)⟩, ⟨678, true, (107003/1000000)⟩, ⟨257, true, (137467/1000000)⟩, ⟨456, true, (24713/125000)⟩, ⟨369, true, (84391/500000)⟩, ⟨47, true, (140431/1000000)⟩, ⟨789, true, (181653/1000000)⟩, ⟨589, true, (30531/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [12, 25, 84], ⟨37, true, (165399/500000)⟩⟩, ⟨.polynomial 27, [94, 93, 4], ⟨245, true, (47963/125000)⟩⟩, ⟨.polynomial 40, [4, 11, 81], ⟨125, true, (356023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 87, 28, 15, 22, 93, 31], ⟨468, true, (144859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [60, 88, 29, 16, 25, 61, 10], ⟨689, true, (44387/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 85, 102, 10, 23, 86, 83], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 85, 103, 104, 110, 98, 17], ⟨267, true, (12491/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 86, 104, 105, 107, 10, 20], ⟨467, true, (140559/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (140559/1000000)⟩, ⟨267, true, (12491/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨689, true, (44387/200000)⟩, ⟨468, true, (144859/1000000)⟩, ⟨125, true, (356023/1000000)⟩, ⟨245, true, (47963/125000)⟩, ⟨37, true, (165399/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨467, true, (140559/1000000)⟩, ⟨267, true, (12491/125000)⟩, ⟨579, true, (2979/25000)⟩, ⟨689, true, (44387/200000)⟩, ⟨468, true, (144859/1000000)⟩, ⟨125, true, (356023/1000000)⟩, ⟨245, true, (47963/125000)⟩, ⟨37, true, (165399/500000)⟩, ⟨13, true, (360041/1000000)⟩, ⟨678, true, (107003/1000000)⟩, ⟨257, true, (137467/1000000)⟩, ⟨456, true, (24713/125000)⟩, ⟨369, true, (84391/500000)⟩, ⟨589, true, (30531/250000)⟩, ⟨489, true, (59827/500000)⟩, ⟨356, true, (181099/1000000)⟩, ⟨237, true, (64223/200000)⟩, ⟨48, true, (164099/500000)⟩, ⟨124, true, (6997/10000)⟩, ⟨45, true, (205809/1000000)⟩, ⟨67, true, (63811/500000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (79176992453/122558593750)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11744691/25100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 24, 27, 28, 30, 33, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [32, 42, 63, 20, 69, 12], ⟨379, true, (169283/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [33, 43, 64, 21, 20, 12, 50], ⟨457, true, (135677/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [34, 44, 65, 22, 19, 6, 16], ⟨478, true, (165517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 12, 67, 23, 78, 19, 65], ⟨236, true, (4037/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [34, 19, 64, 0, 77, 12, 71], ⟨16, true, (39473/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 20, 65, 1, 26, 12, 71], ⟨67, true, (129041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [34, 17, 66, 67, 24, 11], ⟨126, true, (142293/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [29, 52, 7, 55, 25, 0], ⟨127, true, (62787/500000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (62787/500000)⟩, ⟨126, true, (142293/1000000)⟩, ⟨67, true, (129041/1000000)⟩, ⟨16, true, (39473/250000)⟩, ⟨236, true, (4037/31250)⟩, ⟨478, true, (165517/1000000)⟩, ⟨457, true, (135677/1000000)⟩, ⟨379, true, (169283/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [14, 49], ⟨45, true, (103289/500000)⟩⟩, ⟨.polynomial 30, [18, 51], ⟨89, true, (706853/1000000)⟩⟩, ⟨.polynomial 31, [11, 55], ⟨124, true, (349889/500000)⟩⟩, ⟨.polynomial 32, [79, 75, 15], ⟨48, true, (330859/1000000)⟩⟩, ⟨.polynomial 33, [78, 75, 14], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 34, [7, 76, 55], ⟨69, true, (315041/1000000)⟩⟩, ⟨.polynomial 35, [10, 15, 66], ⟨237, true, (5033/15625)⟩⟩, ⟨.polynomial 41, [25, 7, 62], ⟨125, true, (356041/1000000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (356041/1000000)⟩, ⟨237, true, (5033/15625)⟩, ⟨69, true, (315041/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (330859/1000000)⟩, ⟨124, true, (349889/500000)⟩, ⟨89, true, (706853/1000000)⟩, ⟨45, true, (103289/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [69, 15, 59], ⟨139, true, (355283/1000000)⟩⟩, ⟨.polynomial 37, [65, 17, 62], ⟨146, true, (326559/1000000)⟩⟩, ⟨.polynomial 1, [88, 4, 87, 82, 49], ⟨36, true, (55171/500000)⟩⟩, ⟨.polynomial 2, [8, 79, 80, 3, 47], ⟨126, true, (71153/500000)⟩⟩, ⟨.polynomial 4, [91, 74, 1, 76, 59], ⟨356, true, (90619/500000)⟩⟩, ⟨.polynomial 38, [10, 66, 1, 69, 43], ⟨127, true, (31397/250000)⟩⟩, ⟨.polynomial 8, [10, 35, 12, 72, 56], ⟨489, true, (121099/1000000)⟩⟩, ⟨.polynomial 12, [10, 0, 13, 72, 59], ⟨589, true, (122901/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (122901/1000000)⟩, ⟨489, true, (121099/1000000)⟩, ⟨127, true, (31397/250000)⟩, ⟨356, true, (90619/500000)⟩, ⟨126, true, (71153/500000)⟩, ⟨36, true, (55171/500000)⟩, ⟨146, true, (326559/1000000)⟩, ⟨139, true, (355283/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [87, 27, 14, 66, 56], ⟨789, true, (91117/500000)⟩⟩, ⟨.polynomial 14, [31, 90, 76, 46, 14, 91, 52], ⟨47, true, (140601/1000000)⟩⟩, ⟨.polynomial 15, [80, 16, 70, 96, 9, 90, 59], ⟨369, true, (8451/50000)⟩⟩, ⟨.polynomial 18, [33, 81, 87, 86, 88, 83, 56], ⟨456, true, (39581/200000)⟩⟩, ⟨.polynomial 39, [102, 75, 17, 94, 101, 26, 65], ⟨257, true, (34411/250000)⟩⟩, ⟨.polynomial 21, [99, 71, 54, 23, 19, 81, 67], ⟨678, true, (10739/100000)⟩⟩, ⟨.polynomial 22, [11, 25, 84], ⟨13, true, (180617/500000)⟩⟩, ⟨.polynomial 23, [12, 25, 83], ⟨37, true, (332383/1000000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (332383/1000000)⟩, ⟨13, true, (180617/500000)⟩, ⟨678, true, (10739/100000)⟩, ⟨257, true, (34411/250000)⟩, ⟨456, true, (39581/200000)⟩, ⟨369, true, (8451/50000)⟩, ⟨47, true, (140601/1000000)⟩, ⟨789, true, (91117/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [93, 92, 4], ⟨245, true, (76781/200000)⟩⟩, ⟨.polynomial 40, [4, 11, 80], ⟨125, true, (44529/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 86, 28, 15, 22, 92, 31], ⟨468, true, (146131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [59, 87, 29, 16, 25, 60, 10], ⟨689, true, (222361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [73, 84, 101, 10, 23, 85, 82], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 84, 102, 103, 109, 97, 17], ⟨267, true, (99947/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 85, 103, 104, 106, 10, 20], ⟨467, true, (140693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [71, 81, 102, 33, 108, 12], ⟨379, true, (169329/1000000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (169329/1000000)⟩, ⟨467, true, (140693/1000000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨689, true, (222361/1000000)⟩, ⟨468, true, (146131/1000000)⟩, ⟨125, true, (44529/125000)⟩, ⟨245, true, (76781/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨379, true, (169329/1000000)⟩, ⟨467, true, (140693/1000000)⟩, ⟨267, true, (99947/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨689, true, (222361/1000000)⟩, ⟨468, true, (146131/1000000)⟩, ⟨125, true, (44529/125000)⟩, ⟨245, true, (76781/200000)⟩, ⟨37, true, (332383/1000000)⟩, ⟨13, true, (180617/500000)⟩, ⟨678, true, (10739/100000)⟩, ⟨257, true, (34411/250000)⟩, ⟨456, true, (39581/200000)⟩, ⟨589, true, (122901/1000000)⟩, ⟨489, true, (121099/1000000)⟩, ⟨356, true, (90619/500000)⟩, ⟨237, true, (5033/15625)⟩, ⟨48, true, (330859/1000000)⟩, ⟨124, true, (349889/500000)⟩, ⟨45, true, (103289/500000)⟩, ⟨67, true, (129041/1000000)⟩, ⟨27, true, (6037/50000)⟩, ⟨146, false, (77947/125000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11744691/25100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 25, 28, 29, 31, 34, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 41, 62, 20, 19, 12, 48], ⟨457, true, (135867/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [33, 42, 63, 21, 18, 6, 15], ⟨478, true, (83583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 12, 65, 22, 76, 18, 63], ⟨236, true, (64671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 18, 62, 0, 75, 12, 69], ⟨16, true, (79039/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [34, 19, 63, 1, 25, 12, 69], ⟨67, true, (64621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [33, 17, 64, 65, 23, 11], ⟨126, true, (142331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [28, 50, 7, 53, 24, 0], ⟨127, true, (125591/1000000)⟩⟩, ⟨.polynomial 30, [17, 48], ⟨89, true, (17681/25000)⟩⟩]
def state19 : List Endpoint := [⟨89, true, (17681/25000)⟩, ⟨127, true, (125591/1000000)⟩, ⟨126, true, (142331/1000000)⟩, ⟨67, true, (64621/500000)⟩, ⟨16, true, (79039/500000)⟩, ⟨236, true, (64671/500000)⟩, ⟨478, true, (83583/500000)⟩, ⟨457, true, (135867/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [10, 52], ⟨124, true, (699797/1000000)⟩⟩, ⟨.polynomial 32, [76, 72, 14], ⟨48, true, (332131/1000000)⟩⟩, ⟨.polynomial 33, [75, 72, 13], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 34, [6, 73, 52], ⟨69, true, (157621/500000)⟩⟩, ⟨.polynomial 35, [9, 14, 63], ⟨237, true, (322289/1000000)⟩⟩, ⟨.polynomial 41, [24, 6, 59], ⟨125, true, (71247/200000)⟩⟩, ⟨.polynomial 36, [66, 14, 56], ⟨139, true, (355329/1000000)⟩⟩, ⟨.polynomial 1, [84, 3, 83, 78, 46], ⟨36, true, (22073/200000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (22073/200000)⟩, ⟨139, true, (355329/1000000)⟩, ⟨125, true, (71247/200000)⟩, ⟨237, true, (322289/1000000)⟩, ⟨69, true, (157621/500000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (332131/1000000)⟩, ⟨124, true, (699797/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [7, 75, 76, 2, 44], ⟨126, true, (71167/500000)⟩⟩, ⟨.polynomial 4, [87, 70, 1, 72, 56], ⟨356, true, (181257/1000000)⟩⟩, ⟨.polynomial 38, [9, 62, 1, 65, 40], ⟨127, true, (25119/200000)⟩⟩, ⟨.polynomial 8, [9, 32, 11, 68, 53], ⟨489, true, (30403/250000)⟩⟩, ⟨.polynomial 12, [9, 0, 12, 68, 56], ⟨589, true, (123137/1000000)⟩⟩, ⟨.polynomial 13, [83, 25, 13, 62, 53], ⟨789, true, (182393/1000000)⟩⟩, ⟨.polynomial 14, [29, 86, 72, 43, 13, 87, 49], ⟨47, true, (70313/500000)⟩⟩, ⟨.polynomial 15, [76, 15, 66, 92, 8, 86, 56], ⟨369, true, (169073/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (169073/1000000)⟩, ⟨47, true, (70313/500000)⟩, ⟨789, true, (182393/1000000)⟩, ⟨589, true, (123137/1000000)⟩, ⟨489, true, (30403/250000)⟩, ⟨127, true, (25119/200000)⟩, ⟨356, true, (181257/1000000)⟩, ⟨126, true, (71167/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [31, 77, 83, 82, 84, 79, 53], ⟨456, true, (98967/500000)⟩⟩, ⟨.polynomial 39, [98, 71, 16, 90, 97, 24, 62], ⟨257, true, (137669/1000000)⟩⟩, ⟨.polynomial 21, [95, 67, 51, 21, 18, 77, 64], ⟨678, true, (5373/50000)⟩⟩, ⟨.polynomial 22, [11, 23, 80], ⟨13, true, (361443/1000000)⟩⟩, ⟨.polynomial 23, [12, 23, 79], ⟨37, true, (332607/1000000)⟩⟩, ⟨.polynomial 27, [89, 88, 4], ⟨245, true, (191967/500000)⟩⟩, ⟨.polynomial 40, [4, 11, 76], ⟨125, true, (44533/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [55, 82, 26, 15, 21, 88, 29], ⟨468, true, (146663/1000000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (146663/1000000)⟩, ⟨125, true, (44533/125000)⟩, ⟨245, true, (191967/500000)⟩, ⟨37, true, (332607/1000000)⟩, ⟨13, true, (361443/1000000)⟩, ⟨678, true, (5373/50000)⟩, ⟨257, true, (137669/1000000)⟩, ⟨456, true, (98967/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨468, true, (146663/1000000)⟩, ⟨125, true, (44533/125000)⟩, ⟨245, true, (191967/500000)⟩, ⟨37, true, (332607/1000000)⟩, ⟨13, true, (361443/1000000)⟩, ⟨678, true, (5373/50000)⟩, ⟨369, true, (169073/1000000)⟩, ⟨47, true, (70313/500000)⟩, ⟨789, true, (182393/1000000)⟩, ⟨589, true, (123137/1000000)⟩, ⟨489, true, (30403/250000)⟩, ⟨356, true, (181257/1000000)⟩, ⟨126, true, (71167/500000)⟩, ⟨36, true, (22073/200000)⟩, ⟨237, true, (322289/1000000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (332131/1000000)⟩, ⟨89, true, (17681/25000)⟩, ⟨67, true, (64621/500000)⟩, ⟨27, true, (6037/50000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (51832409187/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨349, true, (32912599598037/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 22, 24, 27, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [21, 47, 18, 13, 17, 22, 8], ⟨689, true, (111229/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [34, 44, 60, 8, 16, 45, 42], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 44, 61, 62, 68, 56, 14], ⟨267, true, (99951/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [31, 40, 60, 21, 66, 9], ⟨379, true, (8467/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [32, 41, 61, 22, 20, 4, 14], ⟨478, true, (20979/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 10, 63, 23, 73, 19, 61], ⟨236, true, (12937/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [32, 17, 60, 0, 73, 10, 67], ⟨16, true, (158111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [33, 18, 61, 1, 26, 10, 67], ⟨67, true, (12927/100000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (12927/100000)⟩, ⟨16, true, (158111/1000000)⟩, ⟨236, true, (12937/100000)⟩, ⟨478, true, (20979/125000)⟩, ⟨379, true, (8467/50000)⟩, ⟨267, true, (99951/1000000)⟩, ⟨579, true, (14901/125000)⟩, ⟨689, true, (111229/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [13, 45], ⟨89, true, (70731/100000)⟩⟩, ⟨.polynomial 31, [6, 49], ⟨124, true, (699801/1000000)⟩⟩, ⟨.polynomial 32, [72, 68, 10], ⟨48, true, (332663/1000000)⟩⟩, ⟨.polynomial 33, [71, 68, 9], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 34, [4, 69, 49], ⟨69, true, (31527/100000)⟩⟩, ⟨.polynomial 35, [7, 10, 60], ⟨237, true, (322321/1000000)⟩⟩, ⟨.polynomial 36, [62, 10, 52], ⟨139, true, (17767/50000)⟩⟩, ⟨.polynomial 1, [79, 2, 78, 73, 42], ⟨36, true, (3449/31250)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (3449/31250)⟩, ⟨139, true, (17767/50000)⟩, ⟨237, true, (322321/1000000)⟩, ⟨69, true, (31527/100000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (332663/1000000)⟩, ⟨124, true, (699801/1000000)⟩, ⟨89, true, (70731/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 2, [6, 70, 71, 17, 41], ⟨126, true, (142339/1000000)⟩⟩, ⟨.polynomial 4, [82, 66, 1, 68, 52], ⟨356, true, (181259/1000000)⟩⟩, ⟨.polynomial 8, [7, 27, 9, 63, 48], ⟨489, true, (15223/125000)⟩⟩, ⟨.polynomial 9, [82, 63, 7, 71, 51], ⟨359, true, (43259/250000)⟩⟩, ⟨.polynomial 12, [8, 1, 11, 64, 52], ⟨589, true, (123209/1000000)⟩⟩, ⟨.polynomial 13, [78, 20, 12, 58, 49], ⟨789, true, (91213/500000)⟩⟩, ⟨.polynomial 14, [24, 81, 68, 41, 12, 82, 46], ⟨47, true, (140629/1000000)⟩⟩, ⟨.polynomial 15, [72, 14, 62, 87, 8, 81, 52], ⟨369, true, (169083/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (169083/1000000)⟩, ⟨47, true, (140629/1000000)⟩, ⟨789, true, (91213/500000)⟩, ⟨589, true, (123209/1000000)⟩, ⟨359, true, (43259/250000)⟩, ⟨489, true, (15223/125000)⟩, ⟨356, true, (181259/1000000)⟩, ⟨126, true, (142339/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨369, true, (169083/1000000)⟩, ⟨47, true, (140629/1000000)⟩, ⟨789, true, (91213/500000)⟩, ⟨589, true, (123209/1000000)⟩, ⟨359, true, (43259/250000)⟩, ⟨489, true, (15223/125000)⟩, ⟨356, true, (181259/1000000)⟩, ⟨126, true, (142339/1000000)⟩, ⟨36, true, (3449/31250)⟩, ⟨237, true, (322321/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (332663/1000000)⟩, ⟨89, true, (70731/100000)⟩, ⟨67, true, (12927/100000)⟩, ⟨16, true, (158111/1000000)⟩, ⟨478, true, (20979/125000)⟩, ⟨27, true, (6037/50000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26320734893/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (138765501/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨35, true, (1969510803/3125000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 19, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [56, 32, 19, 13, 12, 41, 29], ⟨678, true, (6717/62500)⟩⟩, ⟨.polynomial 22, [9, 15, 44], ⟨13, true, (361479/1000000)⟩⟩, ⟨.polynomial 23, [10, 15, 43], ⟨37, true, (166319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 44, 16, 11, 14, 49, 18], ⟨468, true, (146881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [22, 45, 17, 12, 16, 23, 6], ⟨689, true, (222477/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [33, 43, 56, 6, 15, 44, 41], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [32, 43, 57, 58, 64, 53, 13], ⟨267, true, (6247/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [30, 39, 56, 20, 62, 7], ⟨379, true, (84671/500000)⟩⟩]
def state26 : List Endpoint := [⟨379, true, (84671/500000)⟩, ⟨267, true, (6247/62500)⟩, ⟨579, true, (119209/1000000)⟩, ⟨689, true, (222477/1000000)⟩, ⟨468, true, (146881/1000000)⟩, ⟨37, true, (166319/500000)⟩, ⟨13, true, (361479/1000000)⟩, ⟨678, true, (6717/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [31, 40, 57, 21, 19, 4, 13], ⟨478, true, (168083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 8, 59, 22, 69, 18, 57], ⟨236, true, (207/1600)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 16, 57, 0, 69, 8, 63], ⟨16, true, (39529/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [32, 17, 58, 1, 27, 8, 63], ⟨67, true, (64637/500000)⟩⟩, ⟨.polynomial 30, [11, 44], ⟨89, true, (353661/500000)⟩⟩, ⟨.polynomial 31, [6, 48], ⟨124, true, (349901/500000)⟩⟩, ⟨.polynomial 32, [68, 64, 10], ⟨48, true, (332881/1000000)⟩⟩, ⟨.polynomial 33, [67, 64, 9], ⟨59, true, (305209/1000000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (305209/1000000)⟩, ⟨48, true, (332881/1000000)⟩, ⟨124, true, (349901/500000)⟩, ⟨89, true, (353661/500000)⟩, ⟨67, true, (64637/500000)⟩, ⟨16, true, (39529/250000)⟩, ⟨236, true, (207/1600)⟩, ⟨478, true, (168083/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [4, 65, 48], ⟨69, true, (157637/500000)⟩⟩, ⟨.polynomial 35, [7, 10, 58], ⟨237, true, (322327/1000000)⟩⟩, ⟨.polynomial 36, [60, 10, 51], ⟨139, true, (177671/500000)⟩⟩, ⟨.polynomial 1, [75, 2, 74, 69, 41], ⟨36, true, (110369/1000000)⟩⟩, ⟨.polynomial 4, [77, 63, 0, 65, 50], ⟨356, true, (9063/50000)⟩⟩, ⟨.polynomial 8, [6, 24, 8, 61, 46], ⟨489, true, (121843/1000000)⟩⟩, ⟨.polynomial 12, [6, 0, 9, 61, 49], ⟨589, true, (3851/31250)⟩⟩, ⟨.polynomial 13, [72, 18, 10, 55, 46], ⟨789, true, (5701/31250)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (5701/31250)⟩, ⟨589, true, (3851/31250)⟩, ⟨489, true, (121843/1000000)⟩, ⟨356, true, (9063/50000)⟩, ⟨36, true, (110369/1000000)⟩, ⟨139, true, (177671/500000)⟩, ⟨237, true, (322327/1000000)⟩, ⟨69, true, (157637/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨789, true, (5701/31250)⟩, ⟨589, true, (3851/31250)⟩, ⟨489, true, (121843/1000000)⟩, ⟨356, true, (9063/50000)⟩, ⟨36, true, (110369/1000000)⟩, ⟨139, true, (177671/500000)⟩, ⟨237, true, (322327/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨48, true, (332881/1000000)⟩, ⟨124, true, (349901/500000)⟩, ⟨89, true, (353661/500000)⟩, ⟨67, true, (64637/500000)⟩, ⟨16, true, (39529/250000)⟩, ⟨478, true, (168083/1000000)⟩, ⟨359, true, (43259/250000)⟩, ⟨27, true, (6037/50000)⟩, ⟨78, false, (586291/1000000)⟩, ⟨37, false, (113389/200000)⟩, ⟨389, true, (110619/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (25131651109079/246097656250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 28, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 55, 56, 58, 60, 64, 65, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [32, 10, 28, 43, 5, 38, 23], ⟨369, true, (33817/200000)⟩⟩, ⟨.polynomial 21, [44, 28, 19, 12, 11, 32, 26], ⟨678, true, (53737/500000)⟩⟩, ⟨.polynomial 22, [6, 14, 34], ⟨13, true, (72297/200000)⟩⟩, ⟨.polynomial 23, [7, 14, 34], ⟨37, true, (332643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 35, 15, 8, 12, 38, 17], ⟨468, true, (73483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [22, 36, 16, 9, 15, 23, 5], ⟨689, true, (2781/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [28, 33, 43, 17, 14, 1, 8], ⟨478, true, (168179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [23, 5, 45, 18, 53, 13, 43], ⟨236, true, (4043/31250)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (4043/31250)⟩, ⟨478, true, (168179/1000000)⟩, ⟨689, true, (2781/12500)⟩, ⟨468, true, (73483/500000)⟩, ⟨37, true, (332643/1000000)⟩, ⟨13, true, (72297/200000)⟩, ⟨678, true, (53737/500000)⟩, ⟨369, true, (33817/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [28, 11, 43, 0, 53, 5, 48], ⟨16, true, (158117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [29, 12, 44, 1, 24, 5, 48], ⟨67, true, (5171/40000)⟩⟩, ⟨.polynomial 30, [8, 37], ⟨89, true, (176831/250000)⟩⟩, ⟨.polynomial 42, [15, 2, 43], ⟨13, true, (180743/500000)⟩⟩, ⟨.polynomial 32, [53, 50, 7], ⟨48, true, (166483/500000)⟩⟩, ⟨.polynomial 34, [3, 50, 40], ⟨69, true, (12611/40000)⟩⟩, ⟨.polynomial 8, [1, 15, 3, 44, 38], ⟨489, true, (15233/125000)⟩⟩, ⟨.polynomial 13, [52, 9, 4, 42, 37], ⟨789, true, (182433/1000000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (182433/1000000)⟩, ⟨489, true, (15233/125000)⟩, ⟨69, true, (12611/40000)⟩, ⟨48, true, (166483/500000)⟩, ⟨13, true, (180743/500000)⟩, ⟨89, true, (176831/250000)⟩, ⟨67, true, (5171/40000)⟩, ⟨16, true, (158117/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [30, 60, 23, 8, 58, 51, 42], ⟨269, true, (137047/1000000)⟩⟩, ⟨.polynomial 26, [9, 0, 16], ⟨239, true, (108877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 49, 8, 22, 5, 52, 11], ⟨468, true, (73499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [36, 50, 9, 23, 8, 37, 3], ⟨689, true, (222481/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [42, 47, 57, 10, 7, 1, 5], ⟨478, true, (84107/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, true⟩, [42, 1, 7, 59, 47, 54, 40], ⟨356, false, (514663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 25, 57, 14, 67, 10, 62], ⟨16, true, (79059/500000)⟩⟩, ⟨.polynomial 42, [27, 0, 55], ⟨13, true, (361487/1000000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (361487/1000000)⟩, ⟨16, true, (79059/500000)⟩, ⟨356, false, (514663/1000000)⟩, ⟨478, true, (84107/500000)⟩, ⟨689, true, (222481/1000000)⟩, ⟨468, true, (73499/500000)⟩, ⟨239, true, (108877/250000)⟩, ⟨269, true, (137047/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨13, true, (361487/1000000)⟩, ⟨356, false, (514663/1000000)⟩, ⟨478, true, (84107/500000)⟩, ⟨468, true, (73499/500000)⟩, ⟨239, true, (108877/250000)⟩, ⟨67, true, (5171/40000)⟩, ⟨36, true, (110369/1000000)⟩, ⟨124, true, (349901/500000)⟩, ⟨37, false, (113389/200000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 3, 5, 6, 14, 28, 33, 41, 52, 53, 55, 56, 58, 62, 65] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [15, 14, 3], ⟨48, true, (166499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 12, 6, 7, 0, 14, 3], ⟨468, true, (14701/100000)⟩⟩, ⟨.polynomial 32, [17, 16, 0], ⟨48, true, (33301/100000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (33301/100000)⟩, ⟨468, true, (14701/100000)⟩, ⟨48, true, (166499/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-361487/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-33301/100000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-108877/250000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-349901/500000),[])]
namespace CoordinateRelation4
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation4
def factor4 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation5
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation5
def factor5 : Polynomial := [((514663/1000000),[4, 13]), ((780381/1000000),[2, 13]), ((-514663/1000000),[12]), ((-780381/1000000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (361487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((361487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (33301/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((33301/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (108877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((108877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (349901/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((349901/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation4.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation4.rel.index facts true).getD [] = (CoordinateRelation4.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.rel.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (514663/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((514663/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor5
    norm_num [CoordinateRelation5.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((31/251),(464071/1000000)), ((31/251),(440987/1000000)), ((717351/1000000),(220/251)), ((455319/1000000),(220/251)), ((529671/1000000),(220/251)), ((112083/200000),(220/251)), ((348791/1000000),(110777/200000)), ((43301/200000),(39741/100000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(108697/200000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(464071/1000000)⟩, ⟨1,3,true,(455319/1000000)⟩, ⟨1,11,false,(108697/200000)⟩, ⟨2,1,false,(440987/1000000)⟩, ⟨3,5,true,(112083/200000)⟩, ⟨4,6,true,(348791/1000000)⟩, ⟨5,7,false,(39741/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  exact coordinate_bounds p hbox hs hstate32


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmpp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmppm
