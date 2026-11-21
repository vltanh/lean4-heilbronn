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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpmppm

/-! The scalar contradiction of the BC/SH route BoundsRpmmpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmppmp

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30012674339/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1483722976673/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8517875387/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1336073387/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((933953106341/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-61742251703/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-39624553207/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-9187969727/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-87417/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6030399807/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((47585324203/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-13258291661/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25403067313/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((6962831013/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-49751132103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨149, false, (454973/1000000)⟩, ⟨145, false, (454973/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (171797/200000)⟩, ⟨134, false, (863141653267/1000000000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨69, false, (530486417947/1000000000000)⟩, ⟨15, false, (501131849/781250000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨13, false, (501131849/781250000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (6030399807/31250000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (67233274071/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (17687719857/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (120847178213/500000000000)⟩, ⟨134, true, (545027/1000000)⟩, ⟨345, true, (28203/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (545027/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (424176732689/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (178731491217/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (454973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((454973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (454973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((454973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (171797/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((171797/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (863141653267/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((863141653267/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (63087809731/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((63087809731/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (530486417947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((530486417947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (501131849/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((501131849/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (56588080691/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((56588080691/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (501131849/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((501131849/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (171797/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((171797/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (6030399807/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6030399807/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (67233274071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-67233274071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (17687719857/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-17687719857/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (120847178213/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-120847178213/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (545027/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-545027/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (28203/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28203/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (545027/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-545027/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (424176732689/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-424176732689/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (178731491217/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-178731491217/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    signed_clause hs C19.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 44, 38], ⟨357, false, (97397/200000)⟩⟩, ⟨.polynomial 1, [45, 38, 43, 39, 11], ⟨79, true, (1646/15625)⟩⟩, ⟨.polynomial 2, [50, 26, 47, 30, 11], ⟨346, true, (140519/1000000)⟩⟩, ⟨.polynomial 3, [50, 27, 48, 28, 12], ⟨356, true, (182681/1000000)⟩⟩, ⟨.polynomial 4, [49, 26, 46, 28, 13], ⟨369, true, (141069/1000000)⟩⟩, ⟨.polynomial 5, [34, 20, 30, 24, 6], ⟨359, true, (3613/25000)⟩⟩, ⟨.polynomial 6, [50, 36, 44, 39, 5], ⟨27, true, (106561/1000000)⟩⟩, ⟨.polynomial 7, [49, 22, 43, 1, 9], ⟨59, true, (113017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (113017/1000000)⟩, ⟨27, true, (106561/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨369, true, (141069/1000000)⟩, ⟨356, true, (182681/1000000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨79, true, (1646/15625)⟩, ⟨357, false, (97397/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 19, 6, 3, 14], ⟨379, true, (149679/1000000)⟩⟩, ⟨.polynomial 9, [28, 22, 26, 24, 9], ⟨569, true, (48237/500000)⟩⟩, ⟨.polynomial 10, [56, 41, 34, 61, 55, 42, 15], ⟨16, true, (7391/50000)⟩⟩, ⟨.polynomial 11, [55, 30, 2, 52, 9, 40, 19], ⟨457, true, (50153/500000)⟩⟩, ⟨.polynomial 12, [37, 23, 27, 33, 6, 26, 14], ⟨567, true, (108301/1000000)⟩⟩, ⟨.polynomial 13, [60, 24, 51, 8, 57, 3, 19], ⟨357, true, (39427/200000)⟩⟩, ⟨.polynomial 14, [7, 52, 44], ⟨25, true, (292561/1000000)⟩⟩, ⟨.polynomial 15, [25, 60, 11], ⟨56, false, (72913/125000)⟩⟩]
def state1 : List Endpoint := [⟨56, false, (72913/125000)⟩, ⟨25, true, (292561/1000000)⟩, ⟨357, true, (39427/200000)⟩, ⟨567, true, (108301/1000000)⟩, ⟨457, true, (50153/500000)⟩, ⟨16, true, (7391/50000)⟩, ⟨569, true, (48237/500000)⟩, ⟨379, true, (149679/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 5, 40], ⟨13, true, (16691/50000)⟩⟩, ⟨.polynomial 17, [56, 55, 5], ⟨45, true, (143153/500000)⟩⟩, ⟨.polynomial 18, [41, 9, 30], ⟨139, true, (335679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [29, 5, 57, 63, 61, 11], ⟨79, true, (22369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [29, 44, 9, 65, 62, 1], ⟨369, true, (149287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [30, 45, 10, 66, 3, 50, 41], ⟨456, true, (157989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [31, 46, 11, 67, 29, 25], ⟨156, false, (702907/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 10, 58, 61, 59, 38, 36], ⟨179, true, (24531/200000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (24531/200000)⟩, ⟨156, false, (702907/1000000)⟩, ⟨456, true, (157989/1000000)⟩, ⟨369, true, (149287/1000000)⟩, ⟨79, true, (22369/200000)⟩, ⟨139, true, (335679/1000000)⟩, ⟨45, true, (143153/500000)⟩, ⟨13, true, (16691/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [30, 35, 4, 59, 71, 20, 18], ⟨357, true, (49779/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [31, 36, 5, 60, 67, 4], ⟨379, true, (7657/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 37, 6, 61, 8, 4, 45], ⟨457, true, (14059/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 24, 58, 61, 77, 10, 67], ⟨16, true, (155919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 25, 59, 62, 21, 72, 67], ⟨67, true, (123439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [34, 26, 60, 63, 59, 4, 2], ⟨567, true, (30749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 48, 53, 57, 24, 49, 45], ⟨579, true, (98551/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 45, 1, 47, 16, 81, 80], ⟨27, true, (119403/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (119403/1000000)⟩, ⟨579, true, (98551/1000000)⟩, ⟨567, true, (30749/250000)⟩, ⟨67, true, (123439/1000000)⟩, ⟨16, true, (155919/1000000)⟩, ⟨457, true, (14059/100000)⟩, ⟨379, true, (7657/50000)⟩, ⟨357, true, (49779/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (119403/1000000)⟩, ⟨579, true, (98551/1000000)⟩, ⟨567, true, (30749/250000)⟩, ⟨67, true, (123439/1000000)⟩, ⟨16, true, (155919/1000000)⟩, ⟨457, true, (14059/100000)⟩, ⟨379, true, (7657/50000)⟩, ⟨357, true, (49779/200000)⟩, ⟨179, true, (24531/200000)⟩, ⟨156, false, (702907/1000000)⟩, ⟨59, true, (113017/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨69, false, (530486417947/1000000000000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨13, false, (501131849/781250000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (17687719857/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28203/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 26, 29, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 55, 56, 57, 58, 61, 62, 63, 66, 68, 70, 71, 74, 75, 77, 81, 82, 84] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [22, 2], ⟨35, true, (361423/500000)⟩⟩, ⟨.polynomial 20, [1, 33, 29], ⟨25, true, (305403/1000000)⟩⟩, ⟨.polynomial 0, [19, 34, 9], ⟨37, false, (51709/100000)⟩⟩, ⟨.polynomial 21, [39, 7, 27], ⟨13, true, (341919/1000000)⟩⟩, ⟨.polynomial 22, [40, 7, 26], ⟨37, true, (309439/1000000)⟩⟩, ⟨.polynomial 23, [38, 37, 10], ⟨45, true, (32659/100000)⟩⟩, ⟨.polynomial 24, [29, 12, 14], ⟨139, true, (73759/200000)⟩⟩, ⟨.polynomial 25, [26, 15, 25], ⟨169, true, (61731/200000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (61731/200000)⟩, ⟨139, true, (73759/200000)⟩, ⟨45, true, (32659/100000)⟩, ⟨37, true, (309439/1000000)⟩, ⟨13, true, (341919/1000000)⟩, ⟨37, false, (51709/100000)⟩, ⟨25, true, (305403/1000000)⟩, ⟨35, true, (361423/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [47, 40, 6, 3, 25], ⟨27, true, (60043/500000)⟩⟩, ⟨.polynomial 1, [4, 19, 43, 41, 26], ⟨79, true, (2317/20000)⟩⟩, ⟨.polynomial 3, [9, 34, 46, 35, 26], ⟨356, true, (186863/1000000)⟩⟩, ⟨.polynomial 27, [7, 12, 4, 43, 42, 18, 26], ⟨157, true, (110729/1000000)⟩⟩, ⟨.polynomial 14, [3, 44, 40], ⟨25, true, (153043/500000)⟩⟩, ⟨.polynomial 15, [30, 49, 2], ⟨56, false, (289561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [31, 21, 46, 9, 53, 1], ⟨27, true, (30083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [12, 37, 18, 51, 9, 42, 20], ⟨456, true, (2721/15625)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (2721/15625)⟩, ⟨27, true, (30083/250000)⟩, ⟨56, false, (289561/500000)⟩, ⟨25, true, (153043/500000)⟩, ⟨157, true, (110729/1000000)⟩, ⟨356, true, (186863/1000000)⟩, ⟨79, true, (2317/20000)⟩, ⟨27, true, (60043/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 18, 19, 48, 47, 36, 8], ⟨179, true, (127631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [31, 35, 7, 20, 16, 6, 28], ⟨357, true, (255153/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 36, 8, 21, 12, 2, 39], ⟨457, true, (151671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 31, 48, 49, 4, 14, 52], ⟨67, true, (130993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [33, 32, 49, 50, 48, 2, 1], ⟨567, true, (7847/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [30, 40, 0, 9, 8, 59, 58], ⟨27, true, (15149/125000)⟩⟩, ⟨.polynomial 19, [44, 1], ⟨35, true, (362701/500000)⟩⟩, ⟨.polynomial 20, [1, 55, 51], ⟨25, true, (38399/125000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (38399/125000)⟩, ⟨35, true, (362701/500000)⟩, ⟨27, true, (15149/125000)⟩, ⟨567, true, (7847/62500)⟩, ⟨67, true, (130993/1000000)⟩, ⟨457, true, (151671/1000000)⟩, ⟨357, true, (255153/1000000)⟩, ⟨179, true, (127631/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [41, 56, 6], ⟨37, false, (31927/62500)⟩⟩, ⟨.polynomial 22, [61, 5, 47], ⟨37, true, (316993/1000000)⟩⟩, ⟨.polynomial 23, [59, 58, 7], ⟨45, true, (337671/1000000)⟩⟩, ⟨.polynomial 25, [46, 10, 45], ⟨169, true, (313631/1000000)⟩⟩, ⟨.polynomial 26, [67, 60, 4, 2, 45], ⟨27, true, (15429/125000)⟩⟩, ⟨.polynomial 1, [3, 39, 63, 61, 46], ⟨79, true, (29211/250000)⟩⟩, ⟨.polynomial 3, [7, 54, 66, 55, 46], ⟨356, true, (93617/500000)⟩⟩, ⟨.polynomial 14, [2, 63, 59], ⟨25, true, (38679/125000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (38679/125000)⟩, ⟨356, true, (93617/500000)⟩, ⟨79, true, (29211/250000)⟩, ⟨27, true, (15429/125000)⟩, ⟨169, true, (313631/1000000)⟩, ⟨45, true, (337671/1000000)⟩, ⟨37, true, (316993/1000000)⟩, ⟨37, false, (31927/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨25, true, (38679/125000)⟩, ⟨356, true, (93617/500000)⟩, ⟨79, true, (29211/250000)⟩, ⟨169, true, (313631/1000000)⟩, ⟨45, true, (337671/1000000)⟩, ⟨37, true, (316993/1000000)⟩, ⟨37, false, (31927/62500)⟩, ⟨35, true, (362701/500000)⟩, ⟨567, true, (7847/62500)⟩, ⟨67, true, (130993/1000000)⟩, ⟨457, true, (151671/1000000)⟩, ⟨357, true, (255153/1000000)⟩, ⟨59, true, (113017/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨69, false, (530486417947/1000000000000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨13, false, (501131849/781250000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (17687719857/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28203/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 14, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [19, 37, 1], ⟨56, false, (578751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [20, 12, 34, 6, 39, 1], ⟨27, true, (124259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [8, 26, 11, 39, 6, 30, 12], ⟨456, true, (178757/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 11, 12, 36, 35, 25, 6], ⟨179, true, (128453/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [20, 24, 6, 13, 11, 5, 17], ⟨357, true, (255763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [21, 25, 7, 14, 9, 2, 28], ⟨457, true, (77391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [21, 20, 36, 37, 4, 11, 40], ⟨67, true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [22, 21, 37, 38, 36, 2, 1], ⟨567, true, (1261/10000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (1261/10000)⟩, ⟨67, true, (66491/500000)⟩, ⟨457, true, (77391/500000)⟩, ⟨357, true, (255763/1000000)⟩, ⟨179, true, (128453/1000000)⟩, ⟨456, true, (178757/1000000)⟩, ⟨27, true, (124259/1000000)⟩, ⟨56, false, (578751/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [32, 0], ⟨35, true, (14519/20000)⟩⟩, ⟨.polynomial 20, [7, 42, 38], ⟨25, true, (310259/1000000)⟩⟩, ⟨.polynomial 0, [29, 43, 5], ⟨37, false, (255111/500000)⟩⟩, ⟨.polynomial 22, [48, 4, 35], ⟨37, true, (159491/500000)⟩⟩, ⟨.polynomial 23, [46, 45, 6], ⟨45, true, (170391/500000)⟩⟩, ⟨.polynomial 25, [34, 9, 33], ⟨169, true, (314453/1000000)⟩⟩, ⟨.polynomial 26, [52, 47, 4, 2, 33], ⟨27, true, (62641/500000)⟩⟩, ⟨.polynomial 1, [3, 27, 50, 48, 34], ⟨79, true, (58553/500000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (58553/500000)⟩, ⟨27, true, (62641/500000)⟩, ⟨169, true, (314453/1000000)⟩, ⟨45, true, (170391/500000)⟩, ⟨37, true, (159491/500000)⟩, ⟨37, false, (255111/500000)⟩, ⟨25, true, (310259/1000000)⟩, ⟨35, true, (14519/20000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [7, 41, 53, 42, 34], ⟨356, true, (187313/1000000)⟩⟩, ⟨.polynomial 14, [2, 50, 46], ⟨25, true, (155641/500000)⟩⟩, ⟨.polynomial 15, [37, 55, 1], ⟨56, false, (36167/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [38, 14, 52, 7, 57, 1], ⟨27, true, (62831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 44, 13, 57, 7, 48, 14], ⟨456, true, (5623/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 54, 53, 43, 7], ⟨179, true, (12859/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [38, 42, 6, 15, 13, 5, 35], ⟨357, true, (255897/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [39, 43, 7, 16, 10, 2, 46], ⟨457, true, (15563/100000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (15563/100000)⟩, ⟨357, true, (255897/1000000)⟩, ⟨179, true, (12859/100000)⟩, ⟨456, true, (5623/31250)⟩, ⟨27, true, (62831/500000)⟩, ⟨56, false, (36167/62500)⟩, ⟨25, true, (155641/500000)⟩, ⟨356, true, (187313/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 38, 54, 55, 4, 12, 58], ⟨67, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 39, 55, 56, 54, 2, 1], ⟨567, true, (25249/200000)⟩⟩, ⟨.polynomial 19, [50, 0], ⟨35, true, (145219/200000)⟩⟩, ⟨.polynomial 20, [7, 60, 56], ⟨25, true, (155831/500000)⟩⟩, ⟨.polynomial 0, [47, 61, 5], ⟨37, false, (63761/125000)⟩⟩, ⟨.polynomial 22, [66, 4, 53], ⟨37, true, (319587/1000000)⟩⟩, ⟨.polynomial 23, [64, 63, 6], ⟨45, true, (34163/100000)⟩⟩, ⟨.polynomial 25, [52, 9, 51], ⟨169, true, (31459/100000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (31459/100000)⟩, ⟨45, true, (34163/100000)⟩, ⟨37, true, (319587/1000000)⟩, ⟨37, false, (63761/125000)⟩, ⟨25, true, (155831/500000)⟩, ⟨35, true, (145219/200000)⟩, ⟨567, true, (25249/200000)⟩, ⟨67, true, (133587/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨169, true, (31459/100000)⟩, ⟨45, true, (34163/100000)⟩, ⟨37, true, (319587/1000000)⟩, ⟨37, false, (63761/125000)⟩, ⟨25, true, (155831/500000)⟩, ⟨35, true, (145219/200000)⟩, ⟨567, true, (25249/200000)⟩, ⟨67, true, (133587/1000000)⟩, ⟨457, true, (15563/100000)⟩, ⟨357, true, (255897/1000000)⟩, ⟨59, true, (113017/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨69, false, (530486417947/1000000000000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨13, false, (501131849/781250000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (17687719857/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28203/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [36, 31, 4, 2, 17], ⟨27, true, (126023/1000000)⟩⟩, ⟨.polynomial 1, [3, 11, 34, 32, 18], ⟨79, true, (23437/200000)⟩⟩, ⟨.polynomial 3, [7, 25, 37, 26, 18], ⟨356, true, (93667/500000)⟩⟩, ⟨.polynomial 14, [2, 34, 30], ⟨25, true, (312023/1000000)⟩⟩, ⟨.polynomial 15, [21, 39, 1], ⟨56, false, (578651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [22, 14, 36, 7, 41, 1], ⟨27, true, (126157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 28, 13, 41, 7, 32, 14], ⟨456, true, (5633/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 38, 37, 27, 7], ⟨179, true, (128613/1000000)⟩⟩]
def state12 : List Endpoint := [⟨179, true, (128613/1000000)⟩, ⟨456, true, (5633/31250)⟩, ⟨27, true, (126157/1000000)⟩, ⟨56, false, (578651/1000000)⟩, ⟨25, true, (312023/1000000)⟩, ⟨356, true, (93667/500000)⟩, ⟨79, true, (23437/200000)⟩, ⟨27, true, (126023/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [22, 26, 6, 15, 13, 5, 19], ⟨357, true, (127967/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [23, 27, 7, 16, 10, 2, 30], ⟨457, true, (77931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [23, 22, 38, 39, 4, 12, 42], ⟨67, true, (133787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [24, 23, 39, 40, 38, 2, 1], ⟨567, true, (25257/200000)⟩⟩, ⟨.polynomial 19, [34, 0], ⟨35, true, (145227/200000)⟩⟩, ⟨.polynomial 20, [7, 44, 40], ⟨25, true, (312157/1000000)⟩⟩, ⟨.polynomial 0, [31, 45, 5], ⟨37, false, (510051/1000000)⟩⟩, ⟨.polynomial 22, [50, 4, 37], ⟨37, true, (319787/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (319787/1000000)⟩, ⟨37, false, (510051/1000000)⟩, ⟨25, true, (312157/1000000)⟩, ⟨35, true, (145227/200000)⟩, ⟨567, true, (25257/200000)⟩, ⟨67, true, (133787/1000000)⟩, ⟨457, true, (77931/500000)⟩, ⟨357, true, (127967/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [48, 47, 6], ⟨45, true, (170931/500000)⟩⟩, ⟨.polynomial 25, [36, 9, 35], ⟨169, true, (314613/1000000)⟩⟩, ⟨.polynomial 26, [54, 49, 4, 2, 35], ⟨27, true, (3157/25000)⟩⟩, ⟨.polynomial 1, [3, 29, 52, 50, 36], ⟨79, true, (29303/250000)⟩⟩, ⟨.polynomial 3, [7, 43, 55, 44, 36], ⟨356, true, (9367/50000)⟩⟩, ⟨.polynomial 14, [2, 52, 48], ⟨25, true, (7807/25000)⟩⟩, ⟨.polynomial 15, [39, 57, 1], ⟨56, false, (115729/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [40, 14, 54, 7, 59, 1], ⟨27, true, (5053/40000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (5053/40000)⟩, ⟨56, false, (115729/200000)⟩, ⟨25, true, (7807/25000)⟩, ⟨356, true, (9367/50000)⟩, ⟨79, true, (29303/250000)⟩, ⟨27, true, (3157/25000)⟩, ⟨169, true, (314613/1000000)⟩, ⟨45, true, (170931/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 46, 13, 59, 7, 50, 14], ⟨456, true, (180343/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 56, 55, 45, 7], ⟨179, true, (128617/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 44, 6, 15, 13, 5, 37], ⟨357, true, (31993/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 45, 7, 16, 10, 2, 48], ⟨457, true, (77963/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 40, 56, 57, 4, 12, 60], ⟨67, true, (66927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [42, 41, 57, 58, 56, 2, 1], ⟨567, true, (15787/125000)⟩⟩, ⟨.polynomial 19, [52, 0], ⟨35, true, (363073/500000)⟩⟩, ⟨.polynomial 20, [7, 62, 58], ⟨25, true, (12493/40000)⟩⟩]
def state15 : List Endpoint := [⟨25, true, (12493/40000)⟩, ⟨35, true, (363073/500000)⟩, ⟨567, true, (15787/125000)⟩, ⟨67, true, (66927/500000)⟩, ⟨457, true, (77963/500000)⟩, ⟨357, true, (31993/125000)⟩, ⟨179, true, (128617/1000000)⟩, ⟨456, true, (180343/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨25, true, (12493/40000)⟩, ⟨35, true, (363073/500000)⟩, ⟨567, true, (15787/125000)⟩, ⟨67, true, (66927/500000)⟩, ⟨457, true, (77963/500000)⟩, ⟨357, true, (31993/125000)⟩, ⟨179, true, (128617/1000000)⟩, ⟨59, true, (113017/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨69, false, (530486417947/1000000000000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨13, false, (501131849/781250000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (17687719857/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (28203/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 0, [14, 28, 5], ⟨37, false, (510041/1000000)⟩⟩, ⟨.polynomial 22, [33, 4, 20], ⟨37, true, (159927/500000)⟩⟩, ⟨.polynomial 23, [31, 30, 6], ⟨45, true, (170963/500000)⟩⟩, ⟨.polynomial 25, [19, 9, 18], ⟨169, true, (314617/1000000)⟩⟩, ⟨.polynomial 26, [37, 32, 4, 2, 18], ⟨27, true, (126367/1000000)⟩⟩, ⟨.polynomial 1, [3, 12, 35, 33, 19], ⟨79, true, (5861/50000)⟩⟩, ⟨.polynomial 3, [7, 26, 38, 27, 19], ⟨356, true, (187341/1000000)⟩⟩, ⟨.polynomial 14, [2, 35, 31], ⟨25, true, (312367/1000000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (312367/1000000)⟩, ⟨356, true, (187341/1000000)⟩, ⟨79, true, (5861/50000)⟩, ⟨27, true, (126367/1000000)⟩, ⟨169, true, (314617/1000000)⟩, ⟨45, true, (170963/500000)⟩, ⟨37, true, (159927/500000)⟩, ⟨37, false, (510041/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [22, 40, 1], ⟨56, false, (144661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [23, 14, 37, 7, 42, 1], ⟨27, true, (63191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 29, 13, 42, 7, 33, 14], ⟨456, true, (180367/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 39, 38, 28, 7], ⟨179, true, (64309/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [23, 27, 6, 15, 13, 5, 20], ⟨357, true, (255947/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [24, 28, 7, 16, 10, 2, 31], ⟨457, true, (19493/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [24, 23, 39, 40, 4, 12, 43], ⟨67, true, (33469/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [25, 24, 40, 41, 39, 2, 1], ⟨567, true, (126299/1000000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (126299/1000000)⟩, ⟨67, true, (33469/250000)⟩, ⟨457, true, (19493/125000)⟩, ⟨357, true, (255947/1000000)⟩, ⟨179, true, (64309/500000)⟩, ⟨456, true, (180367/1000000)⟩, ⟨27, true, (63191/500000)⟩, ⟨56, false, (144661/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [35, 0], ⟨35, true, (726149/1000000)⟩⟩, ⟨.polynomial 20, [7, 45, 41], ⟨25, true, (156191/500000)⟩⟩, ⟨.polynomial 22, [50, 3, 37], ⟨37, true, (79969/250000)⟩⟩, ⟨.polynomial 23, [48, 47, 5], ⟨45, true, (42743/125000)⟩⟩, ⟨.polynomial 25, [36, 8, 35], ⟨169, true, (157309/500000)⟩⟩, ⟨.polynomial 26, [54, 49, 3, 2, 35], ⟨27, true, (31599/250000)⟩⟩, ⟨.polynomial 1, [3, 29, 52, 50, 36], ⟨79, true, (117223/1000000)⟩⟩, ⟨.polynomial 3, [6, 43, 55, 44, 36], ⟨356, true, (93671/500000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (93671/500000)⟩, ⟨79, true, (117223/1000000)⟩, ⟨27, true, (31599/250000)⟩, ⟨169, true, (157309/500000)⟩, ⟨45, true, (42743/125000)⟩, ⟨37, true, (79969/250000)⟩, ⟨25, true, (156191/500000)⟩, ⟨35, true, (726149/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [2, 52, 48], ⟨25, true, (78099/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [39, 12, 53, 6, 58, 0], ⟨27, true, (126401/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 41, 3, 11, 9, 2, 34], ⟨357, true, (63987/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 36, 52, 53, 2, 10, 7], ⟨56, true, (23609/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 37, 53, 54, 2, 9, 57], ⟨67, true, (33471/250000)⟩⟩, ⟨.polynomial 20, [3, 57, 53], ⟨25, true, (312401/1000000)⟩⟩, ⟨.polynomial 22, [62, 1, 49], ⟨37, true, (79971/250000)⟩⟩, ⟨.polynomial 26, [64, 59, 1, 0, 45], ⟨27, true, (63203/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (63203/500000)⟩, ⟨37, true, (79971/250000)⟩, ⟨25, true, (312401/1000000)⟩, ⟨67, true, (33471/250000)⟩, ⟨56, true, (23609/62500)⟩, ⟨357, true, (63987/250000)⟩, ⟨27, true, (126401/1000000)⟩, ⟨25, true, (78099/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨27, true, (63203/500000)⟩, ⟨37, true, (79971/250000)⟩, ⟨56, true, (23609/62500)⟩, ⟨357, true, (63987/250000)⟩, ⟨356, true, (93671/500000)⟩, ⟨169, true, (157309/500000)⟩, ⟨59, true, (113017/1000000)⟩, ⟨359, true, (3613/25000)⟩, ⟨346, true, (140519/1000000)⟩, ⟨234, false, (63087809731/100000000000)⟩, ⟨39, false, (56588080691/68750000000)⟩, ⟨35, false, (171797/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 4, 5, 8, 11, 39, 40, 41, 42, 44, 46, 47, 49, 51, 52, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 1, [1, 6, 22, 20, 11], ⟨79, true, (14653/125000)⟩⟩, ⟨.polynomial 14, [1, 21, 18], ⟨25, true, (156203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [13, 6, 4, 26, 12, 9], ⟨369, false, (2851/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [14, 6, 23, 4, 28, 1], ⟨27, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [13, 12, 22, 23, 0, 5, 25], ⟨67, true, (66943/500000)⟩⟩, ⟨.polynomial 22, [29, 0, 19], ⟨37, true, (159943/500000)⟩⟩, ⟨.polynomial 28, [1, 5, 18], ⟨69, true, (34411/100000)⟩⟩, ⟨.polynomial 1, [1, 13, 29, 27, 18], ⟨79, true, (4689/40000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (4689/40000)⟩, ⟨69, true, (34411/100000)⟩, ⟨37, true, (159943/500000)⟩, ⟨67, true, (66943/500000)⟩, ⟨27, true, (15801/125000)⟩, ⟨369, false, (2851/8000)⟩, ⟨25, true, (156203/500000)⟩, ⟨79, true, (14653/125000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [32, 13, 1, 23, 5], ⟨16, true, (85951/500000)⟩⟩, ⟨.polynomial 16, [33, 0, 24], ⟨13, true, (178951/500000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (178951/500000)⟩, ⟨16, true, (85951/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-178951/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-159943/500000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-4689/40000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation15
def factor15 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation16
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation16
def factor16 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (178951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((178951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨37, true, (159943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((159943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (4689/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((4689/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation16.terms (by simpa [CoordinateRelation16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126977/1000000),(28479/62500)), ((124657/1000000),(397297/1000000)), ((355607/500000),(214261/250000)), ((546721/1000000),(214261/250000)), ((273311/500000),(214261/250000)), ((546721/1000000),(873023/1000000)), ((190773/500000),(607973/1000000)), ((36349/250000),(367171/1000000)), ((177219/1000000),(122119/250000)), ((427823/1000000),(386433/500000)), ((17787/20000),1), ((51709/250000),(133837/250000)), ((124657/1000000),(31657/55000)), ((851153/1000000),1)]

def box0 : Box := [((3957/31250),(5709/12500)), ((124539/1000000),(400633/1000000)), ((711163/1000000),(214731/250000)), ((545027/1000000),(171797/200000)), ((272481/500000),(171797/200000)), ((545027/1000000),(27293/31250)), ((380493/1000000),(609881/1000000)), ((144959/1000000),(370193/1000000)), ((20203/125000),(490089/1000000)), ((83963/200000),(77673/100000)), ((886603/1000000),1), ((19977/100000),(107401/200000)), ((124539/1000000),(31657/55000)), ((849707/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(19977/100000)⟩, ⟨1,13,true,(849707/1000000)⟩, ⟨2,0,false,(5709/12500)⟩, ⟨3,2,false,(214731/250000)⟩, ⟨3,10,true,(886603/1000000)⟩, ⟨3,11,false,(107401/200000)⟩, ⟨4,6,false,(609881/1000000)⟩, ⟨5,8,false,(490089/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3957/31250),(5709/12500)), ((124539/1000000),(50051/125000)), ((711163/1000000),(214731/250000)), ((545027/1000000),(171797/200000)), ((272481/500000),(214731/250000)), ((545027/1000000),(27293/31250)), ((11893/31250),(609881/1000000)), ((144989/1000000),(369979/1000000)), ((2766/15625),(490089/1000000)), ((1067/2500),(774643/1000000)), ((886603/1000000),1), ((19977/100000),(107401/200000)), ((124539/1000000),(31657/55000)), ((849707/1000000),1)]
def cutGroup1 : List Cut := [⟨6,9,false,(774643/1000000)⟩, ⟨7,7,true,(144989/1000000)⟩, ⟨8,1,false,(50051/125000)⟩, ⟨8,6,true,(11893/31250)⟩, ⟨8,7,false,(369979/1000000)⟩, ⟨9,9,true,(1067/2500)⟩, ⟨10,8,true,(2766/15625)⟩, ⟨11,4,false,(214731/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31659/250000),(5709/12500)), ((124539/1000000),(50051/125000)), ((711163/1000000),(214731/250000)), ((68133/125000),(214731/250000)), ((545027/1000000),(214731/250000)), ((68133/125000),(218341/250000)), ((11893/31250),(609881/1000000)), ((144989/1000000),(369979/1000000)), ((2766/15625),(490089/1000000)), ((1067/2500),(774643/1000000)), ((886603/1000000),1), ((206819/1000000),(107401/200000)), ((124539/1000000),(31657/55000)), ((424881/500000),1)]
def cutGroup2 : List Cut := [⟨12,0,true,(31659/250000)⟩, ⟨13,5,false,(218341/250000)⟩, ⟨14,3,false,(214731/250000)⟩, ⟨14,4,true,(545027/1000000)⟩, ⟨15,3,true,(68133/125000)⟩, ⟨16,5,true,(68133/125000)⟩, ⟨0,11,true,(206819/1000000)⟩, ⟨1,13,true,(424881/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31659/250000),(228339/500000)), ((124539/1000000),(50051/125000)), ((711163/1000000),(171477/200000)), ((68133/125000),(214731/250000)), ((545027/1000000),(214731/250000)), ((68133/125000),(218341/250000)), ((11893/31250),(152141/250000)), ((7261/50000),(369979/1000000)), ((2766/15625),(488923/1000000)), ((1067/2500),(386719/500000)), ((444493/500000),1), ((206819/1000000),(33559/62500)), ((124539/1000000),(31657/55000)), ((424881/500000),1)]
def cutGroup3 : List Cut := [⟨2,0,false,(228339/500000)⟩, ⟨3,2,false,(171477/200000)⟩, ⟨3,10,true,(444493/500000)⟩, ⟨3,11,false,(33559/62500)⟩, ⟨4,6,false,(152141/250000)⟩, ⟨5,8,false,(488923/1000000)⟩, ⟨6,9,false,(386719/500000)⟩, ⟨7,7,true,(7261/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63451/500000),(228339/500000)), ((124539/1000000),(398611/1000000)), ((711163/1000000),(171477/200000)), ((68133/125000),(214731/250000)), ((545027/1000000),(171477/200000)), ((68133/125000),(436549/500000)), ((380829/1000000),(152141/250000)), ((7261/50000),(368653/1000000)), ((88563/500000),(488923/1000000)), ((106879/250000),(386719/500000)), ((444493/500000),1), ((206819/1000000),(33559/62500)), ((124539/1000000),(31657/55000)), ((424881/500000),1)]
def cutGroup4 : List Cut := [⟨8,1,false,(398611/1000000)⟩, ⟨8,6,true,(380829/1000000)⟩, ⟨8,7,false,(368653/1000000)⟩, ⟨9,9,true,(106879/250000)⟩, ⟨10,8,true,(88563/500000)⟩, ⟨11,4,false,(171477/200000)⟩, ⟨12,0,true,(63451/500000)⟩, ⟨13,5,false,(436549/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63459/500000),(228339/500000)), ((15579/125000),(398611/1000000)), ((711163/1000000),(171477/200000)), ((273311/500000),(171477/200000)), ((68133/125000),(171477/200000)), ((273311/500000),(436549/500000)), ((380829/1000000),(152141/250000)), ((7261/50000),(368653/1000000)), ((88563/500000),(488923/1000000)), ((106879/250000),(386719/500000)), ((444493/500000),1), ((51709/250000),(33559/62500)), ((15579/125000),(31657/55000)), ((424881/500000),1)]
def cutGroup5 : List Cut := [⟨17,12,true,(15579/125000)⟩, ⟨18,1,true,(15579/125000)⟩, ⟨14,3,false,(171477/200000)⟩, ⟨14,4,true,(68133/125000)⟩, ⟨15,3,true,(273311/500000)⟩, ⟨16,5,true,(273311/500000)⟩, ⟨19,0,true,(63459/500000)⟩, ⟨0,11,true,(51709/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63459/500000),(28479/62500)), ((15579/125000),(398611/1000000)), ((355607/500000),(214261/250000)), ((273311/500000),(171477/200000)), ((68133/125000),(171477/200000)), ((273311/500000),(436541/500000)), ((380829/1000000),(607973/1000000)), ((7261/50000),(368653/1000000)), ((88563/500000),(488923/1000000)), ((106879/250000),(386719/500000)), ((17787/20000),1), ((51709/250000),(133837/250000)), ((15579/125000),(31657/55000)), ((851153/1000000),1)]
def cutGroup6 : List Cut := [⟨1,2,true,(355607/500000)⟩, ⟨1,13,true,(851153/1000000)⟩, ⟨2,0,false,(28479/62500)⟩, ⟨3,2,false,(214261/250000)⟩, ⟨3,10,true,(17787/20000)⟩, ⟨3,11,false,(133837/250000)⟩, ⟨20,5,false,(436541/500000)⟩, ⟨4,6,false,(607973/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63459/500000),(28479/62500)), ((15579/125000),(397297/1000000)), ((355607/500000),(214261/250000)), ((273311/500000),(171477/200000)), ((68133/125000),(171477/200000)), ((273311/500000),(436541/500000)), ((190773/500000),(607973/1000000)), ((36349/250000),(367171/1000000)), ((177219/1000000),(122119/250000)), ((427823/1000000),(386433/500000)), ((17787/20000),1), ((51709/250000),(133837/250000)), ((15579/125000),(31657/55000)), ((851153/1000000),1)]
def cutGroup7 : List Cut := [⟨5,8,false,(122119/250000)⟩, ⟨6,9,false,(386433/500000)⟩, ⟨7,7,true,(36349/250000)⟩, ⟨8,1,false,(397297/1000000)⟩, ⟨8,6,true,(190773/500000)⟩, ⟨8,7,false,(367171/1000000)⟩, ⟨9,9,true,(427823/1000000)⟩, ⟨10,8,true,(177219/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126977/1000000),(28479/62500)), ((124657/1000000),(397297/1000000)), ((355607/500000),(214261/250000)), ((546721/1000000),(214261/250000)), ((273311/500000),(214261/250000)), ((273311/500000),(873023/1000000)), ((190773/500000),(607973/1000000)), ((36349/250000),(367171/1000000)), ((177219/1000000),(122119/250000)), ((427823/1000000),(386433/500000)), ((17787/20000),1), ((51709/250000),(133837/250000)), ((124657/1000000),(31657/55000)), ((851153/1000000),1)]
def cutGroup8 : List Cut := [⟨11,4,false,(214261/250000)⟩, ⟨12,0,true,(126977/1000000)⟩, ⟨13,5,false,(873023/1000000)⟩, ⟨17,12,true,(124657/1000000)⟩, ⟨18,1,true,(124657/1000000)⟩, ⟨14,3,false,(214261/250000)⟩, ⟨14,4,true,(273311/500000)⟩, ⟨15,3,true,(546721/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨16,5,true,(546721/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  exact coordinate_bounds p hbox hs hstate21


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14222839103/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-94912920341/687500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4172795099/62500000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-62682977253/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((893332164743/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-132383479327/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2675474423/62500000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2985326229/31250000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3591/20000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-33610130161/171875000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((42230168367/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-68087755983/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13107854593/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((9391622121/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-29344466177/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨149, false, (453279/1000000)⟩, ⟨145, false, (453279/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (214261/250000)⟩, ⟨134, false, (430829255747/500000000000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨69, false, (66059794387/125000000000)⟩, ⟨15, false, (79924281003/125000000000)⟩, ⟨45, false, (2513990997/3906250000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨13, false, (79924281003/125000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨34, false, (9995804009/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (33610130161/171875000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (67855736469/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35470087399/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7666401093/31250000000)⟩, ⟨134, true, (546721/1000000)⟩, ⟨345, true, (35739/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (546721/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1662128161/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5603157119/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (453279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((453279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (453279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((453279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (214261/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((214261/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (430829255747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((430829255747/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (156921971007/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((156921971007/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (66059794387/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((66059794387/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (79924281003/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((79924281003/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2513990997/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2513990997/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2258588135483/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2258588135483/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (79924281003/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((79924281003/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (214261/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((214261/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (9995804009/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((9995804009/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (33610130161/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-33610130161/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (67855736469/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-67855736469/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35470087399/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35470087399/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (7666401093/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-7666401093/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (546721/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-546721/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (35739/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-35739/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (546721/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-546721/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (1662128161/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1662128161/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5603157119/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5603157119/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (-1,[569, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 46, 40], ⟨357, false, (121261/250000)⟩⟩, ⟨.polynomial 1, [47, 40, 45, 41, 12], ⟨79, true, (52791/500000)⟩⟩, ⟨.polynomial 2, [52, 28, 49, 32, 12], ⟨346, true, (14141/100000)⟩⟩, ⟨.polynomial 3, [52, 29, 50, 30, 13], ⟨356, true, (2867/15625)⟩⟩, ⟨.polynomial 4, [51, 28, 48, 30, 14], ⟨369, true, (141523/1000000)⟩⟩, ⟨.polynomial 5, [36, 23, 32, 26, 6], ⟨359, true, (145769/1000000)⟩⟩, ⟨.polynomial 6, [52, 38, 46, 41, 5], ⟨27, true, (26747/250000)⟩⟩, ⟨.polynomial 7, [51, 25, 45, 1, 9], ⟨59, true, (56593/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (56593/500000)⟩, ⟨27, true, (26747/250000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨369, true, (141523/1000000)⟩, ⟨356, true, (2867/15625)⟩, ⟨346, true, (14141/100000)⟩, ⟨79, true, (52791/500000)⟩, ⟨357, false, (121261/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 21, 6, 3, 14], ⟨379, true, (75201/500000)⟩⟩, ⟨.polynomial 9, [30, 24, 28, 27, 9], ⟨569, true, (24341/250000)⟩⟩, ⟨.polynomial 10, [58, 43, 36, 63, 57, 44, 15], ⟨16, true, (74453/500000)⟩⟩, ⟨.polynomial 11, [24, 38, 28, 37, 1, 36, 13], ⟨567, true, (102149/1000000)⟩⟩, ⟨.polynomial 12, [58, 33, 3, 55, 10, 43, 21], ⟨457, true, (50531/500000)⟩⟩, ⟨.polynomial 13, [2, 30, 28, 53, 51, 1, 19], ⟨157, true, (93277/1000000)⟩⟩, ⟨.polynomial 14, [41, 27, 32, 37, 8, 30, 16], ⟨567, true, (108673/1000000)⟩⟩, ⟨.polynomial 15, [64, 28, 55, 10, 61, 5, 21], ⟨357, true, (99217/500000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (99217/500000)⟩, ⟨567, true, (108673/1000000)⟩, ⟨157, true, (93277/1000000)⟩, ⟨457, true, (50531/500000)⟩, ⟨567, true, (102149/1000000)⟩, ⟨16, true, (74453/500000)⟩, ⟨569, true, (24341/250000)⟩, ⟨379, true, (75201/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 56, 48], ⟨25, true, (73247/250000)⟩⟩, ⟨.polynomial 17, [28, 64, 13], ⟨56, false, (145139/250000)⟩⟩, ⟨.polynomial 18, [65, 7, 44], ⟨13, true, (167453/500000)⟩⟩, ⟨.polynomial 19, [60, 59, 6], ⟨45, true, (143531/500000)⟩⟩, ⟨.polynomial 20, [45, 11, 34], ⟨139, true, (168201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [32, 5, 61, 67, 65, 13], ⟨79, true, (112153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [32, 48, 11, 69, 66, 1], ⟨369, true, (9367/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [33, 49, 12, 70, 3, 54, 45], ⟨456, true, (39853/250000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (39853/250000)⟩, ⟨369, true, (9367/62500)⟩, ⟨79, true, (112153/1000000)⟩, ⟨139, true, (168201/500000)⟩, ⟨45, true, (143531/500000)⟩, ⟨13, true, (167453/500000)⟩, ⟨56, false, (145139/250000)⟩, ⟨25, true, (73247/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [34, 50, 13, 71, 31, 27], ⟨156, false, (70073/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 10, 62, 65, 63, 43, 40], ⟨179, true, (24559/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [32, 39, 4, 63, 75, 22, 20], ⟨357, true, (250249/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 40, 5, 64, 71, 4], ⟨379, true, (153933/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 41, 6, 65, 8, 4, 49], ⟨457, true, (35311/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 26, 62, 65, 81, 10, 71], ⟨16, true, (156399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 27, 63, 66, 23, 76, 71], ⟨67, true, (123709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [36, 28, 64, 67, 63, 4, 2], ⟨567, true, (61723/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (61723/500000)⟩, ⟨67, true, (123709/1000000)⟩, ⟨16, true, (156399/1000000)⟩, ⟨457, true, (35311/250000)⟩, ⟨379, true, (153933/1000000)⟩, ⟨357, true, (250249/1000000)⟩, ⟨179, true, (24559/200000)⟩, ⟨156, false, (70073/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨567, true, (61723/500000)⟩, ⟨67, true, (123709/1000000)⟩, ⟨16, true, (156399/1000000)⟩, ⟨457, true, (35311/250000)⟩, ⟨379, true, (153933/1000000)⟩, ⟨357, true, (250249/1000000)⟩, ⟨179, true, (24559/200000)⟩, ⟨156, false, (70073/100000)⟩, ⟨25, true, (73247/250000)⟩, ⟨157, true, (93277/1000000)⟩, ⟨59, true, (56593/500000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨346, true, (14141/100000)⟩, ⟨134, false, (430829255747/500000000000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨69, false, (66059794387/125000000000)⟩, ⟨45, false, (2513990997/3906250000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨13, false, (79924281003/125000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨34, false, (9995804009/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35470087399/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7666401093/31250000000)⟩, ⟨345, true, (35739/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 15, 18, 24, 26, 29, 36, 37, 38, 40, 41, 42, 43, 44, 45, 48, 50, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 68, 70, 72, 73, 76, 77, 79, 83, 84, 86] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 24, 27, 31, 11, 25, 23], ⟨579, true, (19739/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 23, 1, 10, 9, 44, 43], ⟨27, true, (59771/500000)⟩⟩, ⟨.polynomial 21, [28, 2], ⟨35, true, (22603/31250)⟩⟩, ⟨.polynomial 22, [1, 40, 36], ⟨25, true, (152771/500000)⟩⟩, ⟨.polynomial 0, [23, 41, 9], ⟨37, false, (102759/200000)⟩⟩, ⟨.polynomial 23, [46, 7, 33], ⟨13, true, (342399/1000000)⟩⟩, ⟨.polynomial 24, [47, 7, 32], ⟨37, true, (309709/1000000)⟩⟩, ⟨.polynomial 25, [45, 44, 10], ⟨45, true, (81811/250000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (81811/250000)⟩, ⟨37, true, (309709/1000000)⟩, ⟨13, true, (342399/1000000)⟩, ⟨37, false, (102759/200000)⟩, ⟨25, true, (152771/500000)⟩, ⟨35, true, (22603/31250)⟩, ⟨27, true, (59771/500000)⟩, ⟨579, true, (19739/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [35, 12, 14], ⟨139, true, (5777/15625)⟩⟩, ⟨.polynomial 27, [31, 15, 30], ⟨169, true, (61759/200000)⟩⟩, ⟨.polynomial 28, [54, 47, 6, 3, 29], ⟨27, true, (24101/200000)⟩⟩, ⟨.polynomial 1, [4, 21, 50, 48, 30], ⟨79, true, (116209/1000000)⟩⟩, ⟨.polynomial 3, [9, 40, 53, 41, 30], ⟨356, true, (187749/1000000)⟩⟩, ⟨.polynomial 29, [7, 12, 4, 50, 49, 18, 30], ⟨157, true, (27837/250000)⟩⟩, ⟨.polynomial 16, [3, 51, 47], ⟨25, true, (61301/200000)⟩⟩, ⟨.polynomial 17, [34, 56, 2], ⟨56, false, (115259/200000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (115259/200000)⟩, ⟨25, true, (61301/200000)⟩, ⟨157, true, (27837/250000)⟩, ⟨356, true, (187749/1000000)⟩, ⟨79, true, (116209/1000000)⟩, ⟨27, true, (24101/200000)⟩, ⟨169, true, (61759/200000)⟩, ⟨139, true, (5777/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [35, 21, 53, 9, 60, 1], ⟨27, true, (120853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [12, 43, 18, 58, 9, 49, 20], ⟨456, true, (175323/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 18, 19, 55, 54, 41, 8], ⟨179, true, (7989/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [34, 40, 7, 20, 16, 6, 30], ⟨357, true, (256631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [35, 41, 8, 21, 12, 2, 45], ⟨457, true, (152323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 33, 55, 56, 4, 14, 59], ⟨67, true, (131383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [36, 34, 56, 57, 55, 2, 1], ⟨567, true, (126033/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [30, 45, 0, 9, 8, 66, 65], ⟨27, true, (15167/125000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (15167/125000)⟩, ⟨567, true, (126033/1000000)⟩, ⟨67, true, (131383/1000000)⟩, ⟨457, true, (152323/1000000)⟩, ⟨357, true, (256631/1000000)⟩, ⟨179, true, (7989/62500)⟩, ⟨456, true, (175323/1000000)⟩, ⟨27, true, (120853/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨27, true, (15167/125000)⟩, ⟨567, true, (126033/1000000)⟩, ⟨67, true, (131383/1000000)⟩, ⟨457, true, (152323/1000000)⟩, ⟨357, true, (256631/1000000)⟩, ⟨179, true, (7989/62500)⟩, ⟨59, true, (56593/500000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨346, true, (14141/100000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨69, false, (66059794387/125000000000)⟩, ⟨45, false, (2513990997/3906250000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨13, false, (79924281003/125000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨34, false, (9995804009/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35470087399/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35739/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 21, [20, 1], ⟨35, true, (725883/1000000)⟩⟩, ⟨.polynomial 22, [1, 30, 26], ⟨25, true, (38417/125000)⟩⟩, ⟨.polynomial 0, [16, 31, 6], ⟨37, false, (507413/1000000)⟩⟩, ⟨.polynomial 24, [36, 5, 23], ⟨37, true, (317383/1000000)⟩⟩, ⟨.polynomial 25, [34, 33, 7], ⟨45, true, (338323/1000000)⟩⟩, ⟨.polynomial 27, [22, 10, 21], ⟨169, true, (9807/31250)⟩⟩, ⟨.polynomial 28, [41, 35, 4, 2, 20], ⟨27, true, (24781/200000)⟩⟩, ⟨.polynomial 1, [3, 13, 38, 36, 21], ⟨79, true, (117223/1000000)⟩⟩]
def state7 : List Endpoint := [⟨79, true, (117223/1000000)⟩, ⟨27, true, (24781/200000)⟩, ⟨169, true, (9807/31250)⟩, ⟨45, true, (338323/1000000)⟩, ⟨37, true, (317383/1000000)⟩, ⟨37, false, (507413/1000000)⟩, ⟨25, true, (38417/125000)⟩, ⟨35, true, (725883/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 3, [7, 29, 41, 30, 21], ⟨356, true, (301/1600)⟩⟩, ⟨.polynomial 30, [33, 43, 4, 36, 8, 35, 24], ⟨256, true, (140391/1000000)⟩⟩, ⟨.polynomial 16, [3, 39, 35], ⟨25, true, (61981/200000)⟩⟩, ⟨.polynomial 17, [25, 44, 2], ⟨56, false, (575919/1000000)⟩⟩, ⟨.polynomial 31, [26, 8, 41], ⟨357, false, (446661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [27, 17, 42, 9, 48, 2], ⟨27, true, (15607/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [11, 34, 16, 47, 9, 38, 17], ⟨456, true, (564/3125)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [26, 18, 44, 45, 49, 41, 5], ⟨267, true, (12481/125000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (12481/125000)⟩, ⟨456, true, (564/3125)⟩, ⟨27, true, (15607/125000)⟩, ⟨357, false, (446661/1000000)⟩, ⟨56, false, (575919/1000000)⟩, ⟨25, true, (61981/200000)⟩, ⟨256, true, (140391/1000000)⟩, ⟨356, true, (301/1600)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 17, 18, 45, 44, 34, 10], ⟨179, true, (64329/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [27, 33, 9, 19, 16, 8, 24], ⟨357, true, (1029/4000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [28, 34, 10, 20, 13, 3, 37], ⟨457, true, (6223/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 27, 45, 46, 5, 15, 49], ⟨67, true, (133421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 28, 46, 47, 45, 2, 1], ⟨567, true, (126607/1000000)⟩⟩, ⟨.polynomial 21, [41, 0], ⟨35, true, (726457/1000000)⟩⟩, ⟨.polynomial 0, [36, 51, 4], ⟨37, false, (253397/500000)⟩⟩, ⟨.polynomial 24, [56, 3, 43], ⟨37, true, (319421/1000000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (319421/1000000)⟩, ⟨37, false, (253397/500000)⟩, ⟨35, true, (726457/1000000)⟩, ⟨567, true, (126607/1000000)⟩, ⟨67, true, (133421/1000000)⟩, ⟨457, true, (6223/40000)⟩, ⟨357, true, (1029/4000)⟩, ⟨179, true, (64329/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [54, 53, 5], ⟨45, true, (13663/40000)⟩⟩, ⟨.polynomial 32, [52, 9, 45], ⟨237, true, (35731/125000)⟩⟩, ⟨.polynomial 27, [43, 9, 42], ⟨169, true, (157329/500000)⟩⟩, ⟨.polynomial 1, [3, 33, 58, 56, 41], ⟨79, true, (29373/250000)⟩⟩, ⟨.polynomial 3, [6, 49, 61, 50, 41], ⟨356, true, (188209/1000000)⟩⟩, ⟨.polynomial 6, [5, 54, 58, 3, 16], ⟨27, true, (15753/125000)⟩⟩, ⟨.polynomial 16, [0, 59, 55], ⟨25, true, (39003/125000)⟩⟩, ⟨.polynomial 17, [45, 64, 2], ⟨56, false, (115167/200000)⟩⟩]
def state10 : List Endpoint := [⟨56, false, (115167/200000)⟩, ⟨25, true, (39003/125000)⟩, ⟨27, true, (15753/125000)⟩, ⟨356, true, (188209/1000000)⟩, ⟨79, true, (29373/250000)⟩, ⟨169, true, (157329/500000)⟩, ⟨237, true, (35731/125000)⟩, ⟨45, true, (13663/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [46, 14, 61, 8, 67, 1], ⟨27, true, (126383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [10, 53, 13, 66, 8, 57, 14], ⟨456, true, (181719/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 63, 62, 52, 7], ⟨179, true, (64399/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [45, 51, 7, 15, 13, 6, 42], ⟨357, true, (16087/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [46, 52, 8, 16, 11, 2, 55], ⟨457, true, (156467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 45, 63, 64, 4, 13, 67], ⟨67, true, (134067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 46, 64, 65, 63, 2, 1], ⟨567, true, (3169/25000)⟩⟩, ⟨.polynomial 21, [59, 0], ⟨35, true, (72661/100000)⟩⟩]
def state11 : List Endpoint := [⟨35, true, (72661/100000)⟩, ⟨567, true, (3169/25000)⟩, ⟨67, true, (134067/1000000)⟩, ⟨457, true, (156467/1000000)⟩, ⟨357, true, (16087/62500)⟩, ⟨179, true, (64399/500000)⟩, ⟨456, true, (181719/1000000)⟩, ⟨27, true, (126383/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨35, true, (72661/100000)⟩, ⟨567, true, (3169/25000)⟩, ⟨67, true, (134067/1000000)⟩, ⟨457, true, (156467/1000000)⟩, ⟨357, true, (16087/62500)⟩, ⟨179, true, (64399/500000)⟩, ⟨27, true, (126383/1000000)⟩, ⟨59, true, (56593/500000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨346, true, (14141/100000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨69, false, (66059794387/125000000000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨13, false, (79924281003/125000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35470087399/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35739/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [6, 28, 24], ⟨25, true, (312383/1000000)⟩⟩, ⟨.polynomial 0, [15, 29, 5], ⟨37, false, (126663/250000)⟩⟩, ⟨.polynomial 24, [34, 4, 21], ⟨37, true, (320067/1000000)⟩⟩, ⟨.polynomial 25, [32, 31, 6], ⟨45, true, (342467/1000000)⟩⟩, ⟨.polynomial 27, [20, 9, 19], ⟨169, true, (157399/500000)⟩⟩, ⟨.polynomial 28, [38, 33, 4, 2, 19], ⟨27, true, (3961/31250)⟩⟩, ⟨.polynomial 1, [3, 13, 36, 34, 20], ⟨79, true, (117577/1000000)⟩⟩, ⟨.polynomial 3, [7, 27, 39, 28, 20], ⟨356, true, (188231/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (188231/1000000)⟩, ⟨79, true, (117577/1000000)⟩, ⟨27, true, (3961/31250)⟩, ⟨169, true, (157399/500000)⟩, ⟨45, true, (342467/1000000)⟩, ⟨37, true, (320067/1000000)⟩, ⟨37, false, (126663/250000)⟩, ⟨25, true, (312383/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [2, 36, 32], ⟨25, true, (19547/62500)⟩⟩, ⟨.polynomial 17, [23, 41, 1], ⟨56, false, (575813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [24, 14, 38, 7, 43, 1], ⟨27, true, (12689/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 30, 13, 43, 7, 34, 14], ⟨456, true, (182057/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 40, 39, 29, 7], ⟨179, true, (64411/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [24, 28, 6, 15, 13, 5, 21], ⟨357, true, (25743/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [25, 29, 7, 16, 10, 2, 32], ⟨457, true, (78357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [25, 24, 40, 41, 4, 12, 44], ⟨67, true, (134277/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (134277/1000000)⟩, ⟨457, true, (78357/500000)⟩, ⟨357, true, (25743/100000)⟩, ⟨179, true, (64411/500000)⟩, ⟨456, true, (182057/1000000)⟩, ⟨27, true, (12689/100000)⟩, ⟨56, false, (575813/1000000)⟩, ⟨25, true, (19547/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [26, 25, 41, 42, 40, 2, 1], ⟨567, true, (63401/500000)⟩⟩, ⟨.polynomial 21, [36, 0], ⟨35, true, (181663/250000)⟩⟩, ⟨.polynomial 22, [7, 46, 42], ⟨25, true, (31289/100000)⟩⟩, ⟨.polynomial 0, [33, 47, 5], ⟨37, false, (253307/500000)⟩⟩, ⟨.polynomial 24, [52, 4, 39], ⟨37, true, (320277/1000000)⟩⟩, ⟨.polynomial 25, [50, 49, 6], ⟨45, true, (171357/500000)⟩⟩, ⟨.polynomial 27, [38, 9, 37], ⟨169, true, (157411/500000)⟩⟩, ⟨.polynomial 28, [56, 51, 4, 2, 37], ⟨27, true, (63509/500000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (63509/500000)⟩, ⟨169, true, (157411/500000)⟩, ⟨45, true, (171357/500000)⟩, ⟨37, true, (320277/1000000)⟩, ⟨37, false, (253307/500000)⟩, ⟨25, true, (31289/100000)⟩, ⟨35, true, (181663/250000)⟩, ⟨567, true, (63401/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [3, 31, 54, 52, 38], ⟨79, true, (23521/200000)⟩⟩, ⟨.polynomial 3, [7, 45, 57, 46, 38], ⟨356, true, (188237/1000000)⟩⟩, ⟨.polynomial 16, [2, 54, 50], ⟨25, true, (156509/500000)⟩⟩, ⟨.polynomial 17, [41, 59, 1], ⟨56, false, (575807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [42, 14, 56, 7, 61, 1], ⟨27, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 48, 13, 61, 7, 52, 14], ⟨456, true, (182151/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 13, 14, 58, 57, 47, 7], ⟨179, true, (128827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [42, 46, 6, 15, 13, 5, 39], ⟨357, true, (257441/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (257441/1000000)⟩, ⟨179, true, (128827/1000000)⟩, ⟨456, true, (182151/1000000)⟩, ⟨27, true, (63533/500000)⟩, ⟨56, false, (575807/1000000)⟩, ⟨25, true, (156509/500000)⟩, ⟨356, true, (188237/1000000)⟩, ⟨79, true, (23521/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [43, 47, 7, 16, 10, 2, 50], ⟨457, true, (156783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 42, 58, 59, 4, 12, 62], ⟨67, true, (33587/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 43, 59, 60, 58, 2, 1], ⟨567, true, (63407/500000)⟩⟩, ⟨.polynomial 21, [54, 0], ⟨35, true, (90833/125000)⟩⟩, ⟨.polynomial 22, [7, 64, 60], ⟨25, true, (156533/500000)⟩⟩, ⟨.polynomial 0, [51, 65, 5], ⟨37, false, (506603/1000000)⟩⟩, ⟨.polynomial 24, [70, 4, 57], ⟨37, true, (80087/250000)⟩⟩, ⟨.polynomial 25, [68, 67, 6], ⟨45, true, (342783/1000000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (342783/1000000)⟩, ⟨37, true, (80087/250000)⟩, ⟨37, false, (506603/1000000)⟩, ⟨25, true, (156533/500000)⟩, ⟨35, true, (90833/125000)⟩, ⟨567, true, (63407/500000)⟩, ⟨67, true, (33587/250000)⟩, ⟨457, true, (156783/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨45, true, (342783/1000000)⟩, ⟨37, true, (80087/250000)⟩, ⟨37, false, (506603/1000000)⟩, ⟨25, true, (156533/500000)⟩, ⟨35, true, (90833/125000)⟩, ⟨67, true, (33587/250000)⟩, ⟨457, true, (156783/1000000)⟩, ⟨357, true, (257441/1000000)⟩, ⟨179, true, (128827/1000000)⟩, ⟨59, true, (56593/500000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨346, true, (14141/100000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨69, false, (66059794387/125000000000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨13, false, (79924281003/125000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35470087399/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35739/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [18, 8, 17], ⟨169, true, (314827/1000000)⟩⟩, ⟨.polynomial 28, [36, 31, 4, 2, 17], ⟨27, true, (12711/100000)⟩⟩, ⟨.polynomial 1, [3, 11, 34, 32, 18], ⟨79, true, (58807/500000)⟩⟩, ⟨.polynomial 3, [7, 25, 37, 26, 18], ⟨356, true, (188239/1000000)⟩⟩, ⟨.polynomial 16, [2, 34, 30], ⟨25, true, (31311/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [21, 12, 35, 6, 40, 0], ⟨27, true, (63563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [8, 27, 11, 40, 6, 31, 12], ⟨456, true, (182177/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [20, 24, 4, 12, 11, 3, 17], ⟨357, true, (64361/250000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (64361/250000)⟩, ⟨456, true, (182177/1000000)⟩, ⟨27, true, (63563/500000)⟩, ⟨25, true, (31311/100000)⟩, ⟨356, true, (188239/1000000)⟩, ⟨79, true, (58807/500000)⟩, ⟨27, true, (12711/100000)⟩, ⟨169, true, (314827/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [21, 25, 5, 13, 8, 1, 28], ⟨457, true, (78401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [21, 20, 36, 37, 3, 10, 40], ⟨67, true, (33593/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [22, 21, 37, 38, 36, 2, 1], ⟨567, true, (126817/1000000)⟩⟩, ⟨.polynomial 21, [32, 0], ⟨35, true, (726667/1000000)⟩⟩, ⟨.polynomial 22, [6, 42, 38], ⟨25, true, (156563/500000)⟩⟩, ⟨.polynomial 0, [29, 43, 5], ⟨37, false, (2533/5000)⟩⟩, ⟨.polynomial 24, [48, 4, 35], ⟨37, true, (80093/250000)⟩⟩, ⟨.polynomial 25, [46, 45, 6], ⟨45, true, (171401/500000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (171401/500000)⟩, ⟨37, true, (80093/250000)⟩, ⟨37, false, (2533/5000)⟩, ⟨25, true, (156563/500000)⟩, ⟨35, true, (726667/1000000)⟩, ⟨567, true, (126817/1000000)⟩, ⟨67, true, (33593/250000)⟩, ⟨457, true, (78401/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [51, 46, 3, 1, 32], ⟨27, true, (127141/1000000)⟩⟩, ⟨.polynomial 1, [2, 26, 49, 47, 33], ⟨79, true, (117617/1000000)⟩⟩, ⟨.polynomial 16, [1, 48, 44], ⟨25, true, (313141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [35, 11, 49, 4, 54, 0], ⟨27, true, (127147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [6, 41, 10, 54, 4, 45, 11], ⟨456, true, (22773/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [34, 38, 3, 11, 9, 17, 31], ⟨357, true, (51489/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [35, 39, 4, 12, 6, 1, 42], ⟨457, true, (156807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 34, 50, 51, 4, 11, 7], ⟨56, true, (94701/250000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (94701/250000)⟩, ⟨457, true, (156807/1000000)⟩, ⟨357, true, (51489/200000)⟩, ⟨456, true, (22773/125000)⟩, ⟨27, true, (127147/1000000)⟩, ⟨25, true, (313141/1000000)⟩, ⟨79, true, (117617/1000000)⟩, ⟨27, true, (127141/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 35, 51, 52, 4, 9, 55], ⟨67, true, (6719/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 36, 52, 53, 51, 3, 2], ⟨567, true, (63409/500000)⟩⟩, ⟨.polynomial 21, [47, 0], ⟨35, true, (181667/250000)⟩⟩, ⟨.polynomial 22, [7, 57, 53], ⟨25, true, (313147/1000000)⟩⟩, ⟨.polynomial 24, [62, 3, 49], ⟨37, true, (16019/50000)⟩⟩, ⟨.polynomial 28, [64, 59, 1, 0, 45], ⟨27, true, (7947/62500)⟩⟩, ⟨.polynomial 1, [1, 39, 62, 60, 46], ⟨79, true, (58809/500000)⟩⟩, ⟨.polynomial 3, [4, 53, 65, 54, 46], ⟨356, true, (2353/12500)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (2353/12500)⟩, ⟨79, true, (58809/500000)⟩, ⟨27, true, (7947/62500)⟩, ⟨37, true, (16019/50000)⟩, ⟨25, true, (313147/1000000)⟩, ⟨35, true, (181667/250000)⟩, ⟨567, true, (63409/500000)⟩, ⟨67, true, (6719/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨356, true, (2353/12500)⟩, ⟨79, true, (58809/500000)⟩, ⟨27, true, (7947/62500)⟩, ⟨37, true, (16019/50000)⟩, ⟨567, true, (63409/500000)⟩, ⟨67, true, (6719/50000)⟩, ⟨56, true, (94701/250000)⟩, ⟨357, true, (51489/200000)⟩, ⟨169, true, (314827/1000000)⟩, ⟨59, true, (56593/500000)⟩, ⟨359, true, (145769/1000000)⟩, ⟨346, true, (14141/100000)⟩, ⟨234, false, (156921971007/250000000000)⟩, ⟨39, false, (2258588135483/2750000000000)⟩, ⟨35, false, (214261/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 6, 7, 8, 10, 31, 41, 42, 43, 44, 46, 48, 49, 50, 51, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [2, 25, 21], ⟨25, true, (4893/15625)⟩⟩, ⟨.polynomial 17, [15, 30, 1], ⟨56, false, (143951/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [16, 2, 8, 31, 15, 12], ⟨369, false, (176679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [17, 10, 28, 6, 33, 2], ⟨27, true, (63577/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [2, 8, 9, 29, 28, 21, 12], ⟨179, true, (32207/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [17, 16, 27, 28, 1, 8, 31], ⟨67, true, (134383/1000000)⟩⟩, ⟨.polynomial 24, [35, 0, 24], ⟨37, true, (320383/1000000)⟩⟩, ⟨.polynomial 33, [1, 8, 22], ⟨69, true, (345001/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (345001/1000000)⟩, ⟨37, true, (320383/1000000)⟩, ⟨67, true, (134383/1000000)⟩, ⟨179, true, (32207/250000)⟩, ⟨27, true, (63577/500000)⟩, ⟨369, false, (176679/500000)⟩, ⟨56, false, (143951/250000)⟩, ⟨25, true, (4893/15625)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [24, 3, 23], ⟨169, true, (78707/250000)⟩⟩, ⟨.polynomial 1, [2, 18, 36, 34, 23], ⟨79, true, (117619/1000000)⟩⟩, ⟨.polynomial 34, [39, 1, 2, 29, 7], ⟨16, true, (173659/1000000)⟩⟩, ⟨.polynomial 18, [40, 0, 30], ⟨13, true, (359659/1000000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (359659/1000000)⟩, ⟨16, true, (173659/1000000)⟩, ⟨79, true, (117619/1000000)⟩, ⟨169, true, (78707/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-359659/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-320383/1000000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-117619/1000000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (359659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((359659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨37, true, (320383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((320383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (117619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((117619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((127069/1000000),(453093/1000000)), ((124683/1000000),(79211/200000)), ((177807/250000),(856567/1000000)), ((547081/1000000),(856567/1000000)), ((547057/1000000),(856567/1000000)), ((547081/1000000),(872931/1000000)), ((381977/1000000),(607239/1000000)), ((29111/200000),(45751/125000)), ((5557/31250),(487911/1000000)), ((214357/500000),(770997/1000000)), ((889993/1000000),1), ((26031/125000),(534579/1000000)), ((124683/1000000),(31657/55000)), ((425917/500000),1)]

def box0 : Box := [((126977/1000000),(453373/1000000)), ((124657/1000000),(397297/1000000)), ((355607/500000),(1371/1600)), ((546721/1000000),(214261/250000)), ((273311/500000),(214261/250000)), ((546721/1000000),(873023/1000000)), ((190773/500000),(303821/500000)), ((36349/250000),(367171/1000000)), ((177219/1000000),(19529/40000)), ((427823/1000000),(386433/500000)), ((444783/500000),1), ((103633/500000),(535007/1000000)), ((124657/1000000),(31657/55000)), ((42573/50000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(103633/500000)⟩, ⟨1,13,true,(42573/50000)⟩, ⟨2,0,false,(453373/1000000)⟩, ⟨3,2,false,(1371/1600)⟩, ⟨3,10,true,(444783/500000)⟩, ⟨3,11,false,(535007/1000000)⟩, ⟨4,6,false,(303821/500000)⟩, ⟨5,8,false,(19529/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126977/1000000),(453373/1000000)), ((124657/1000000),(198369/500000)), ((355607/500000),(1371/1600)), ((546721/1000000),(214261/250000)), ((273311/500000),(1371/1600)), ((546721/1000000),(873023/1000000)), ((381741/1000000),(303821/500000)), ((72733/500000),(73329/200000)), ((177783/1000000),(19529/40000)), ((17141/40000),(771467/1000000)), ((444783/500000),1), ((103633/500000),(535007/1000000)), ((124657/1000000),(31657/55000)), ((42573/50000),1)]
def cutGroup1 : List Cut := [⟨6,9,false,(771467/1000000)⟩, ⟨7,7,true,(72733/500000)⟩, ⟨8,1,false,(198369/500000)⟩, ⟨8,6,true,(381741/1000000)⟩, ⟨8,7,false,(73329/200000)⟩, ⟨9,9,true,(17141/40000)⟩, ⟨10,8,true,(177783/1000000)⟩, ⟨11,4,false,(1371/1600)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127011/1000000),(453373/1000000)), ((31167/250000),(198369/500000)), ((355607/500000),(1371/1600)), ((273419/500000),(1371/1600)), ((546721/1000000),(1371/1600)), ((273419/500000),(872989/1000000)), ((381741/1000000),(303821/500000)), ((72733/500000),(73329/200000)), ((177783/1000000),(19529/40000)), ((17141/40000),(771467/1000000)), ((444783/500000),1), ((103633/500000),(535007/1000000)), ((31167/250000),(31657/55000)), ((42573/50000),1)]
def cutGroup2 : List Cut := [⟨12,0,true,(127011/1000000)⟩, ⟨13,5,false,(872989/1000000)⟩, ⟨14,12,true,(31167/250000)⟩, ⟨15,1,true,(31167/250000)⟩, ⟨16,3,false,(1371/1600)⟩, ⟨16,4,true,(546721/1000000)⟩, ⟨17,3,true,(273419/500000)⟩, ⟨18,5,true,(273419/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127011/1000000),(56657/125000)), ((31167/250000),(198369/500000)), ((177807/250000),(107079/125000)), ((273419/500000),(1371/1600)), ((546721/1000000),(1371/1600)), ((273419/500000),(872989/1000000)), ((381741/1000000),(303681/500000)), ((72733/500000),(73329/200000)), ((177783/1000000),(19529/40000)), ((17141/40000),(771467/1000000)), ((35597/40000),1), ((52049/250000),(267411/500000)), ((31167/250000),(31657/55000)), ((425807/500000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(52049/250000)⟩, ⟨1,2,true,(177807/250000)⟩, ⟨1,13,true,(425807/500000)⟩, ⟨2,0,false,(56657/125000)⟩, ⟨3,2,false,(107079/125000)⟩, ⟨3,10,true,(35597/40000)⟩, ⟨3,11,false,(267411/500000)⟩, ⟨4,6,false,(303681/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127011/1000000),(56657/125000)), ((31167/250000),(396303/1000000)), ((177807/250000),(107079/125000)), ((273419/500000),(1371/1600)), ((546721/1000000),(1371/1600)), ((273419/500000),(872989/1000000)), ((381859/1000000),(303681/500000)), ((145523/1000000),(366271/1000000)), ((11113/62500),(122001/250000)), ((214329/500000),(96397/125000)), ((35597/40000),1), ((52049/250000),(267411/500000)), ((31167/250000),(31657/55000)), ((425807/500000),1)]
def cutGroup4 : List Cut := [⟨5,8,false,(122001/250000)⟩, ⟨6,9,false,(96397/125000)⟩, ⟨7,7,true,(145523/1000000)⟩, ⟨8,1,false,(396303/1000000)⟩, ⟨8,6,true,(381859/1000000)⟩, ⟨8,7,false,(366271/1000000)⟩, ⟨9,9,true,(214329/500000)⟩, ⟨10,8,true,(11113/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25411/200000),(56657/125000)), ((124683/1000000),(396303/1000000)), ((177807/250000),(107079/125000)), ((547057/1000000),(107079/125000)), ((273419/500000),(107079/125000)), ((273419/500000),(174589/200000)), ((381859/1000000),(303681/500000)), ((145523/1000000),(366271/1000000)), ((11113/62500),(122001/250000)), ((214329/500000),(96397/125000)), ((35597/40000),1), ((52049/250000),(267411/500000)), ((124683/1000000),(31657/55000)), ((425807/500000),1)]
def cutGroup5 : List Cut := [⟨11,4,false,(107079/125000)⟩, ⟨12,0,true,(25411/200000)⟩, ⟨13,5,false,(174589/200000)⟩, ⟨14,12,true,(124683/1000000)⟩, ⟨15,1,true,(124683/1000000)⟩, ⟨16,3,false,(107079/125000)⟩, ⟨16,4,true,(273419/500000)⟩, ⟨17,3,true,(547057/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25411/200000),(453093/1000000)), ((124683/1000000),(396303/1000000)), ((177807/250000),(856567/1000000)), ((547057/1000000),(107079/125000)), ((273419/500000),(107079/125000)), ((547057/1000000),(174589/200000)), ((381859/1000000),(607239/1000000)), ((145523/1000000),(366271/1000000)), ((11113/62500),(122001/250000)), ((214329/500000),(96397/125000)), ((889993/1000000),1), ((26031/125000),(534579/1000000)), ((124683/1000000),(31657/55000)), ((425917/500000),1)]
def cutGroup6 : List Cut := [⟨18,5,true,(547057/1000000)⟩, ⟨0,11,true,(26031/125000)⟩, ⟨1,13,true,(425917/500000)⟩, ⟨2,0,false,(453093/1000000)⟩, ⟨3,2,false,(856567/1000000)⟩, ⟨3,10,true,(889993/1000000)⟩, ⟨3,11,false,(534579/1000000)⟩, ⟨4,6,false,(607239/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25411/200000),(453093/1000000)), ((124683/1000000),(79211/200000)), ((177807/250000),(856567/1000000)), ((547057/1000000),(107079/125000)), ((273419/500000),(107079/125000)), ((547057/1000000),(174589/200000)), ((381977/1000000),(607239/1000000)), ((29111/200000),(45751/125000)), ((5557/31250),(487911/1000000)), ((214357/500000),(770997/1000000)), ((889993/1000000),1), ((26031/125000),(534579/1000000)), ((124683/1000000),(31657/55000)), ((425917/500000),1)]
def cutGroup7 : List Cut := [⟨5,8,false,(487911/1000000)⟩, ⟨6,9,false,(770997/1000000)⟩, ⟨7,7,true,(29111/200000)⟩, ⟨8,1,false,(79211/200000)⟩, ⟨8,6,true,(381977/1000000)⟩, ⟨8,7,false,(45751/125000)⟩, ⟨9,9,true,(214357/500000)⟩, ⟨10,8,true,(5557/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨11,4,false,(856567/1000000)⟩, ⟨12,0,true,(127069/1000000)⟩, ⟨13,5,false,(872931/1000000)⟩, ⟨16,3,false,(856567/1000000)⟩, ⟨16,4,true,(547057/1000000)⟩, ⟨17,3,true,(547081/1000000)⟩, ⟨18,5,true,(547081/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  exact coordinate_bounds p hbox hs hstate22


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmppmp
