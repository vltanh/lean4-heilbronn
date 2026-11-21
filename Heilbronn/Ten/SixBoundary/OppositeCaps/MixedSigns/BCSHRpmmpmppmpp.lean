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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpmppmp

/-! The scalar contradiction of the BC/SH route Rpmmpmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmppmpp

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-59688562739/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-306492155971/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((32068457873/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-32065767031/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((21941219209/275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16740631291/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5487637579/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-96741651513/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-181073/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2162003431163/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((7987364471/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-428857199/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-53030581637/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((22299454799/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-15310302561/250000000000))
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

def seeds : List Endpoint := [⟨149, false, (452919/1000000)⟩, ⟨145, false, (452919/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (4939731123/7812500000)⟩, ⟨358, false, (376534369009/1000000000000)⟩, ⟨134, false, (53830779063/62500000000)⟩, ⟨345, false, (429395460957/1000000000000)⟩, ⟨246, false, (285934779317/1000000000000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨25, false, (18897180113/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨469, true, (2162003431163/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (34005260187/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (49194617377/200000000000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (176350878309/500000000000)⟩, ⟨258, true, (7742436111/31250000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (177877895147/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (416945183089/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (26612080921/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (44859339049/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (452919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((452919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (452919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((452919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (4939731123/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((4939731123/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (376534369009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((376534369009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (53830779063/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((53830779063/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (429395460957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((429395460957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) false (285934779317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((285934779317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217722671847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217722671847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (97812454209/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((97812454209/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (182971/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((182971/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (527772857571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((527772857571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (828521459797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((828521459797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (9029487433247/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((9029487433247/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (261445609281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((261445609281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (319440387877/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((319440387877/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (856567/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((856567/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (399347756879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((399347756879/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (18897180113/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((18897180113/31250000000))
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
    floor_seed hs (5,1,8) true (298188350581/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-298188350581/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (2162003431163/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2162003431163/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (34005260187/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-34005260187/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (567918044799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-567918044799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (49194617377/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-49194617377/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (547081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-547081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (143433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-143433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (176350878309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-176350878309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (7742436111/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-7742436111/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (177877895147/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-177877895147/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (416945183089/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-416945183089/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (26612080921/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-26612080921/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (44859339049/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-44859339049/250000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,1,6,8⟩
def clause : Clause := [[(-1,[123, 268]), (-1,[236, 128]), (1,[238, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(-1,[345, 268]), (-1,[458, 236]), (1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 5 8
def clause : Clause := [[(1,[35, 278]), (-1,[358, 27]), (-1,[58, 237]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 0 3 1 6
def clause : Clause := [[(1,[13, 568]), (-1,[136, 58]), (-1,[16, 358]), (-1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(-1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(-1,[235, 579]), (-1,[257, 359]), (1,[259, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (-1,[56, 268]), (1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 58, 53], ⟨357, false, (484567/1000000)⟩⟩, ⟨.polynomial 1, [59, 52, 57, 54, 17], ⟨79, true, (105641/1000000)⟩⟩, ⟨.polynomial 2, [68, 45, 66, 48, 12], ⟨28, true, (137839/1000000)⟩⟩, ⟨.polynomial 3, [52, 44, 51, 45, 12], ⟨126, true, (30031/200000)⟩⟩, ⟨.polynomial 4, [65, 41, 61, 44, 21], ⟨358, true, (130913/1000000)⟩⟩, ⟨.polynomial 5, [67, 40, 64, 44, 20], ⟨346, true, (70809/500000)⟩⟩, ⟨.polynomial 6, [67, 41, 65, 42, 21], ⟨356, true, (183693/1000000)⟩⟩, ⟨.polynomial 7, [66, 40, 63, 42, 22], ⟨369, true, (35409/250000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (35409/250000)⟩, ⟨356, true, (183693/1000000)⟩, ⟨346, true, (70809/500000)⟩, ⟨358, true, (130913/1000000)⟩, ⟨126, true, (30031/200000)⟩, ⟨28, true, (137839/1000000)⟩, ⟨79, true, (105641/1000000)⟩, ⟨357, false, (484567/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 37, 45, 38, 14], ⟨148, true, (36987/250000)⟩⟩, ⟨.polynomial 9, [49, 33, 45, 37, 10], ⟨359, true, (29213/200000)⟩⟩, ⟨.polynomial 10, [68, 54, 63, 57, 9], ⟨27, true, (107093/1000000)⟩⟩, ⟨.polynomial 11, [68, 40, 63, 48, 15], ⟨48, true, (171891/1000000)⟩⟩, ⟨.polynomial 12, [68, 36, 62, 2, 14], ⟨59, true, (56613/500000)⟩⟩, ⟨.polynomial 13, [69, 32, 11, 5, 24], ⟨379, true, (150641/1000000)⟩⟩, ⟨.polynomial 14, [42, 35, 40, 38, 14], ⟨569, true, (48823/500000)⟩⟩, ⟨.polynomial 15, [76, 56, 10, 78, 67, 63, 29], ⟨256, true, (220873/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (220873/1000000)⟩, ⟨569, true, (48823/500000)⟩, ⟨379, true, (150641/1000000)⟩, ⟨59, true, (56613/500000)⟩, ⟨48, true, (171891/1000000)⟩, ⟨27, true, (107093/1000000)⟩, ⟨359, true, (29213/200000)⟩, ⟨148, true, (36987/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 57, 45, 64, 53, 0, 23], ⟨358, true, (74369/500000)⟩⟩, ⟨.polynomial 17, [56, 58, 8, 65, 54, 13, 20], ⟨246, true, (62157/500000)⟩⟩, ⟨.polynomial 18, [1, 7, 70, 65, 75, 62, 34], ⟨278, true, (92347/500000)⟩⟩, ⟨.polynomial 19, [79, 60, 54, 16, 78, 61, 28], ⟨16, true, (182919/1000000)⟩⟩, ⟨.polynomial 20, [79, 1, 52, 17, 78, 61, 29], ⟨67, true, (17873/125000)⟩⟩, ⟨.polynomial 21, [79, 49, 7, 76, 19, 61, 34], ⟨457, true, (101269/1000000)⟩⟩, ⟨.polynomial 22, [57, 74, 2, 5, 81, 47, 37], ⟨568, true, (29337/200000)⟩⟩, ⟨.polynomial 23, [84, 42, 13, 2, 10, 55, 36], ⟨567, true, (116897/1000000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (116897/1000000)⟩, ⟨568, true, (29337/200000)⟩, ⟨457, true, (101269/1000000)⟩, ⟨67, true, (17873/125000)⟩, ⟨16, true, (182919/1000000)⟩, ⟨278, true, (92347/500000)⟩, ⟨246, true, (62157/500000)⟩, ⟨358, true, (74369/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 1, 85, 65, 88, 55, 34], ⟨68, true, (142277/1000000)⟩⟩, ⟨.polynomial 25, [86, 44, 78, 17, 83, 10, 36], ⟨357, true, (49717/250000)⟩⟩, ⟨.polynomial 26, [15, 79, 70], ⟨25, true, (293093/1000000)⟩⟩, ⟨.polynomial 27, [43, 86, 20], ⟨56, false, (289937/500000)⟩⟩, ⟨.polynomial 28, [87, 7, 60], ⟨37, true, (41123/125000)⟩⟩, ⟨.polynomial 29, [88, 4, 60], ⟨38, true, (328277/1000000)⟩⟩, ⟨.polynomial 30, [84, 83, 8], ⟨45, true, (287269/1000000)⟩⟩, ⟨.polynomial 31, [79, 13, 25], ⟨234, true, (89733/250000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (89733/250000)⟩, ⟨45, true, (287269/1000000)⟩, ⟨38, true, (328277/1000000)⟩, ⟨37, true, (41123/125000)⟩, ⟨56, false, (289937/500000)⟩, ⟨25, true, (293093/1000000)⟩, ⟨357, true, (49717/250000)⟩, ⟨68, true, (142277/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 18, 52], ⟨139, true, (336641/1000000)⟩⟩, ⟨.polynomial 33, [4, 47], ⟨78, true, (40207/250000)⟩⟩, ⟨.polynomial 34, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 35, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [55, 81, 90, 26, 7, 83, 20], ⟨378, true, (196383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [54, 12, 91, 9, 104, 11], ⟨27, true, (61333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 13, 92, 10, 95, 26], ⟨79, true, (29709/250000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (29709/250000)⟩, ⟨27, true, (61333/500000)⟩, ⟨378, true, (196383/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨78, true, (40207/250000)⟩, ⟨139, true, (336641/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨79, true, (29709/250000)⟩, ⟨27, true, (61333/500000)⟩, ⟨378, true, (196383/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨78, true, (40207/250000)⟩, ⟨139, true, (336641/1000000)⟩, ⟨234, true, (89733/250000)⟩, ⟨45, true, (287269/1000000)⟩, ⟨38, true, (328277/1000000)⟩, ⟨37, true, (41123/125000)⟩, ⟨56, false, (289937/500000)⟩, ⟨25, true, (293093/1000000)⟩, ⟨357, true, (49717/250000)⟩, ⟨567, true, (116897/1000000)⟩, ⟨67, true, (17873/125000)⟩, ⟨16, true, (182919/1000000)⟩, ⟨358, true, (74369/500000)⟩, ⟨256, true, (220873/1000000)⟩, ⟨379, true, (150641/1000000)⟩, ⟨59, true, (56613/500000)⟩, ⟨48, true, (171891/1000000)⟩, ⟨359, true, (29213/200000)⟩, ⟨356, true, (183693/1000000)⟩, ⟨346, true, (70809/500000)⟩, ⟨145, false, (452919/1000000)⟩, ⟨358, false, (376534369009/1000000000000)⟩, ⟨134, false, (53830779063/62500000000)⟩, ⟨246, false, (285934779317/1000000000000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (34005260187/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (49194617377/200000000000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (177877895147/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (416945183089/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (26612080921/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (44859339049/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 24, 26, 27, 28, 30, 33, 34, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 88, 90, 92, 93, 94, 96, 99, 101, 102, 103, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [38, 14, 65, 11, 38], ⟨357, false, (434583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [38, 54, 18, 69, 6, 4], ⟨26, false, (106377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [39, 55, 19, 70, 69, 9], ⟨369, true, (150027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 56, 20, 71, 12, 61, 52], ⟨456, true, (160159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 57, 21, 72, 68, 22, 49], ⟨568, true, (41907/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [40, 25, 5, 16, 69, 23, 48], ⟨578, true, (80259/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [18, 21, 22, 71, 69, 50, 47], ⟨179, true, (12283/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, false⟩, [41, 1, 13, 72, 78, 26, 66], ⟨267, true, (117821/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (117821/1000000)⟩, ⟨179, true, (12283/100000)⟩, ⟨578, true, (80259/500000)⟩, ⟨568, true, (41907/200000)⟩, ⟨456, true, (160159/1000000)⟩, ⟨369, true, (150027/1000000)⟩, ⟨26, false, (106377/500000)⟩, ⟨357, false, (434583/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [41, 48, 8, 24, 77, 32, 31], ⟨357, true, (25109/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 49, 9, 25, 76, 6], ⟨379, true, (19509/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [43, 50, 10, 26, 19, 6, 57], ⟨457, true, (71177/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [44, 51, 11, 27, 75, 6, 54], ⟨578, true, (88161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [43, 62, 71, 74, 84, 82, 34], ⟨46, true, (234037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [44, 63, 72, 75, 26, 82, 77], ⟨56, true, (104457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [45, 64, 73, 76, 15, 25, 20], ⟨67, true, (90389/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [46, 65, 74, 77, 76, 69, 60], ⟨156, true, (187993/500000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (187993/500000)⟩, ⟨67, true, (90389/500000)⟩, ⟨56, true, (104457/250000)⟩, ⟨46, true, (234037/1000000)⟩, ⟨578, true, (88161/500000)⟩, ⟨457, true, (71177/500000)⟩, ⟨379, true, (19509/125000)⟩, ⟨357, true, (25109/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [47, 66, 75, 78, 76, 7, 4], ⟨567, true, (150383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 63, 69, 73, 40, 64, 61], ⟨579, true, (98729/1000000)⟩⟩, ⟨.polynomial 37, [69, 1], ⟨35, true, (750233/1000000)⟩⟩, ⟨.polynomial 38, [20, 84, 79], ⟨25, true, (154333/500000)⟩⟩, ⟨.polynomial 39, [88, 7, 45], ⟨34, true, (93731/200000)⟩⟩, ⟨.polynomial 40, [59, 89, 7], ⟨356, false, (345739/1000000)⟩⟩, ⟨.polynomial 0, [60, 87, 13], ⟨37, false, (512477/1000000)⟩⟩, ⟨.polynomial 41, [91, 8, 74], ⟨37, true, (183389/500000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (183389/500000)⟩, ⟨37, false, (512477/1000000)⟩, ⟨356, false, (345739/1000000)⟩, ⟨34, true, (93731/200000)⟩, ⟨25, true, (154333/500000)⟩, ⟨35, true, (750233/1000000)⟩, ⟨579, true, (98729/1000000)⟩, ⟨567, true, (150383/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [90, 89, 13], ⟨45, true, (164177/500000)⟩⟩, ⟨.polynomial 43, [90, 10, 8], ⟨56, true, (424161/1000000)⟩⟩, ⟨.polynomial 44, [91, 32, 14], ⟨58, true, (8603/20000)⟩⟩, ⟨.polynomial 45, [89, 19, 78], ⟨237, true, (303821/1000000)⟩⟩, ⟨.polynomial 46, [80, 18, 21], ⟨139, true, (185951/500000)⟩⟩, ⟨.polynomial 47, [71, 22, 69], ⟨169, true, (30883/100000)⟩⟩, ⟨.polynomial 1, [6, 51, 97, 95, 68], ⟨79, true, (15479/125000)⟩⟩, ⟨.polynomial 5, [10, 84, 99, 88, 68], ⟨346, true, (147857/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (147857/1000000)⟩, ⟨79, true, (15479/125000)⟩, ⟨169, true, (30883/100000)⟩, ⟨139, true, (185951/500000)⟩, ⟨237, true, (303821/1000000)⟩, ⟨58, true, (8603/20000)⟩, ⟨56, true, (424161/1000000)⟩, ⟨45, true, (164177/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (147857/1000000)⟩, ⟨79, true, (15479/125000)⟩, ⟨169, true, (30883/100000)⟩, ⟨139, true, (185951/500000)⟩, ⟨237, true, (303821/1000000)⟩, ⟨58, true, (8603/20000)⟩, ⟨56, true, (424161/1000000)⟩, ⟨45, true, (164177/500000)⟩, ⟨37, true, (183389/500000)⟩, ⟨37, false, (512477/1000000)⟩, ⟨356, false, (345739/1000000)⟩, ⟨34, true, (93731/200000)⟩, ⟨25, true, (154333/500000)⟩, ⟨35, true, (750233/1000000)⟩, ⟨579, true, (98729/1000000)⟩, ⟨567, true, (150383/1000000)⟩, ⟨156, true, (187993/500000)⟩, ⟨67, true, (90389/500000)⟩, ⟨46, true, (234037/1000000)⟩, ⟨457, true, (71177/500000)⟩, ⟨357, true, (25109/100000)⟩, ⟨568, true, (41907/200000)⟩, ⟨26, false, (106377/500000)⟩, ⟨357, false, (434583/1000000)⟩, ⟨378, true, (196383/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨78, true, (40207/250000)⟩, ⟨234, true, (89733/250000)⟩, ⟨38, true, (328277/1000000)⟩, ⟨56, false, (289937/500000)⟩, ⟨358, true, (74369/500000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨145, false, (452919/1000000)⟩, ⟨358, false, (376534369009/1000000000000)⟩, ⟨246, false, (285934779317/1000000000000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (177877895147/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 27, 30, 31, 34, 36, 38, 40, 42, 44, 50, 53, 55, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 103, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [13, 56, 69, 57, 43], ⟨356, true, (191879/1000000)⟩⟩, ⟨.polynomial 7, [70, 4, 69, 57, 44], ⟨369, true, (3879/25000)⟩⟩, ⟨.polynomial 48, [71, 26, 30, 56, 11], ⟨368, true, (9521/100000)⟩⟩, ⟨.polynomial 49, [72, 19, 9, 59, 13], ⟨16, true, (21523/100000)⟩⟩, ⟨.polynomial 10, [12, 66, 70, 8, 27], ⟨27, true, (143507/1000000)⟩⟩, ⟨.polynomial 11, [33, 58, 10, 63, 39], ⟨48, true, (187323/1000000)⟩⟩, ⟨.polynomial 50, [60, 37, 52, 19, 4, 72, 35], ⟨379, true, (32673/200000)⟩⟩, ⟨.polynomial 51, [18, 68, 65, 77, 1, 71, 49], ⟨246, true, (133211/1000000)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (133211/1000000)⟩, ⟨379, true, (32673/200000)⟩, ⟨48, true, (187323/1000000)⟩, ⟨27, true, (143507/1000000)⟩, ⟨16, true, (21523/100000)⟩, ⟨368, true, (9521/100000)⟩, ⟨369, true, (3879/25000)⟩, ⟨356, true, (191879/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [21, 69, 38, 78, 13, 72, 50], ⟨256, true, (236393/1000000)⟩⟩, ⟨.polynomial 52, [17, 70, 33, 79, 35, 73, 51], ⟨267, true, (64383/500000)⟩⟩, ⟨.polynomial 16, [70, 71, 63, 74, 68, 1, 45], ⟨358, true, (76893/500000)⟩⟩, ⟨.polynomial 53, [82, 30, 38, 77, 22, 73, 34], ⟨24, true, (41513/200000)⟩⟩, ⟨.polynomial 24, [83, 33, 25, 73, 24, 9, 50], ⟨68, true, (162111/1000000)⟩⟩, ⟨.polynomial 54, [35, 42, 4], ⟨25, false, (111247/200000)⟩⟩, ⟨.polynomial 26, [9, 80, 76], ⟨25, true, (329507/1000000)⟩⟩, ⟨.polynomial 55, [84, 33, 15], ⟨34, true, (237447/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (237447/500000)⟩, ⟨25, true, (329507/1000000)⟩, ⟨25, false, (111247/200000)⟩, ⟨68, true, (162111/1000000)⟩, ⟨24, true, (41513/200000)⟩, ⟨358, true, (76893/500000)⟩, ⟨267, true, (64383/500000)⟩, ⟨256, true, (236393/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [60, 85, 15], ⟨56, false, (71461/125000)⟩⟩, ⟨.polynomial 56, [61, 25, 83], ⟨357, false, (396789/1000000)⟩⟩, ⟨.polynomial 57, [87, 14, 74], ⟨13, true, (40123/100000)⟩⟩, ⟨.polynomial 58, [0, 60, 44], ⟨139, false, (668633/1000000)⟩⟩, ⟨.polynomial 29, [89, 7, 17], ⟨38, true, (350321/1000000)⟩⟩, ⟨.polynomial 31, [85, 13, 21], ⟨234, true, (93517/250000)⟩⟩, ⟨.polynomial 59, [86, 13, 21], ⟨235, true, (65159/125000)⟩⟩, ⟨.polynomial 60, [87, 13, 77], ⟨237, true, (157383/500000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (157383/500000)⟩, ⟨235, true, (65159/125000)⟩, ⟨234, true, (93517/250000)⟩, ⟨38, true, (350321/1000000)⟩, ⟨139, false, (668633/1000000)⟩, ⟨13, true, (40123/100000)⟩, ⟨357, false, (396789/1000000)⟩, ⟨56, false, (71461/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [88, 85, 21], ⟨238, true, (28121/100000)⟩⟩, ⟨.polynomial 33, [33, 67], ⟨78, true, (22413/125000)⟩⟩, ⟨.polynomial 62, [4], ⟨123, true, (93517/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [13, 89, 93, 22, 6, 2, 16], ⟨378, true, (4159/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [72, 48, 94, 36, 99, 13], ⟨27, true, (15119/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [72, 85, 25, 98, 13, 88], ⟨346, true, (29753/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 86, 26, 99, 35, 19, 80], ⟨568, true, (43007/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [40, 85, 48, 100, 10, 3], ⟨368, true, (10131/100000)⟩⟩]
def state12 : List Endpoint := [⟨368, true, (10131/100000)⟩, ⟨568, true, (43007/200000)⟩, ⟨346, true, (29753/200000)⟩, ⟨27, true, (15119/100000)⟩, ⟨378, true, (4159/20000)⟩, ⟨123, true, (93517/250000)⟩, ⟨78, true, (22413/125000)⟩, ⟨238, true, (28121/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [41, 86, 49, 101, 39, 92, 51], ⟨456, true, (22061/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 48, 50, 99, 98, 82, 35], ⟨179, true, (12811/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [73, 80, 35, 51, 47, 33, 66], ⟨357, true, (65819/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [74, 81, 36, 52, 42, 2, 87], ⟨457, true, (154061/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [75, 82, 37, 53, 41, 5, 84], ⟨578, true, (181043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [74, 5, 98, 101, 25, 21, 31], ⟨46, true, (6523/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [75, 6, 99, 102, 23, 51, 43], ⟨56, true, (113359/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [76, 7, 100, 103, 10, 47, 13], ⟨67, true, (209117/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (209117/1000000)⟩, ⟨56, true, (113359/250000)⟩, ⟨46, true, (6523/25000)⟩, ⟨578, true, (181043/1000000)⟩, ⟨457, true, (154061/1000000)⟩, ⟨357, true, (65819/250000)⟩, ⟨179, true, (12811/100000)⟩, ⟨456, true, (22061/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨67, true, (209117/1000000)⟩, ⟨56, true, (113359/250000)⟩, ⟨46, true, (6523/25000)⟩, ⟨578, true, (181043/1000000)⟩, ⟨457, true, (154061/1000000)⟩, ⟨357, true, (65819/250000)⟩, ⟨179, true, (12811/100000)⟩, ⟨368, true, (10131/100000)⟩, ⟨568, true, (43007/200000)⟩, ⟨346, true, (29753/200000)⟩, ⟨27, true, (15119/100000)⟩, ⟨378, true, (4159/20000)⟩, ⟨123, true, (93517/250000)⟩, ⟨78, true, (22413/125000)⟩, ⟨237, true, (157383/500000)⟩, ⟨235, true, (65159/125000)⟩, ⟨139, false, (668633/1000000)⟩, ⟨13, true, (40123/100000)⟩, ⟨357, false, (396789/1000000)⟩, ⟨56, false, (71461/125000)⟩, ⟨68, true, (162111/1000000)⟩, ⟨358, true, (76893/500000)⟩, ⟨246, true, (133211/1000000)⟩, ⟨379, true, (32673/200000)⟩, ⟨579, true, (98729/1000000)⟩, ⟨26, false, (106377/500000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨145, false, (452919/1000000)⟩, ⟨358, false, (376534369009/1000000000000)⟩, ⟨246, false, (285934779317/1000000000000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (177877895147/500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 27, 29, 32, 33, 54, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [32, 7, 55, 58, 57, 52, 45], ⟨156, true, (377209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [33, 8, 56, 59, 57, 6, 4], ⟨567, true, (77201/500000)⟩⟩, ⟨.polynomial 37, [51, 0], ⟨35, true, (188563/250000)⟩⟩, ⟨.polynomial 38, [13, 63, 59], ⟨25, true, (33719/100000)⟩⟩, ⟨.polynomial 39, [67, 6, 13], ⟨34, true, (100537/200000)⟩⟩, ⟨.polynomial 40, [44, 68, 6], ⟨356, false, (310131/1000000)⟩⟩, ⟨.polynomial 0, [45, 66, 11], ⟨37, false, (500291/1000000)⟩⟩, ⟨.polynomial 41, [70, 7, 56], ⟨37, true, (395117/1000000)⟩⟩]
def state14 : List Endpoint := [⟨37, true, (395117/1000000)⟩, ⟨37, false, (500291/1000000)⟩, ⟨356, false, (310131/1000000)⟩, ⟨34, true, (100537/200000)⟩, ⟨25, true, (33719/100000)⟩, ⟨35, true, (188563/250000)⟩, ⟨567, true, (77201/500000)⟩, ⟨156, true, (377209/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 63, [71, 28, 15], ⟨38, true, (356421/1000000)⟩⟩, ⟨.polynomial 42, [70, 69, 13], ⟨45, true, (340061/1000000)⟩⟩, ⟨.polynomial 43, [70, 10, 8], ⟨56, true, (456519/1000000)⟩⟩, ⟨.polynomial 44, [71, 24, 14], ⟨58, true, (453347/1000000)⟩⟩, ⟨.polynomial 64, [70, 34, 21], ⟨234, true, (5859/15625)⟩⟩, ⟨.polynomial 47, [55, 19, 54], ⟨169, true, (31411/100000)⟩⟩, ⟨.polynomial 65, [11, 73, 31, 40, 50], ⟨15, true, (140797/1000000)⟩⟩, ⟨.polynomial 5, [10, 66, 78, 69, 53], ⟨346, true, (152811/1000000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (152811/1000000)⟩, ⟨15, true, (140797/1000000)⟩, ⟨169, true, (31411/100000)⟩, ⟨234, true, (5859/15625)⟩, ⟨58, true, (453347/1000000)⟩, ⟨56, true, (456519/1000000)⟩, ⟨45, true, (340061/1000000)⟩, ⟨38, true, (356421/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [13, 67, 79, 68, 54], ⟨356, true, (12029/62500)⟩⟩, ⟨.polynomial 48, [80, 28, 8, 66, 10], ⟨368, true, (104911/1000000)⟩⟩, ⟨.polynomial 66, [81, 41, 80, 67, 11], ⟨369, true, (159377/1000000)⟩⟩, ⟨.polynomial 67, [16, 67, 9, 40, 54], ⟨345, true, (147783/1000000)⟩⟩, ⟨.polynomial 68, [35, 44, 76, 47, 38], ⟨259, true, (163937/1000000)⟩⟩, ⟨.polynomial 9, [1, 65, 73, 68, 49], ⟨359, true, (73479/500000)⟩⟩, ⟨.polynomial 49, [85, 21, 11, 73, 16], ⟨16, true, (62503/250000)⟩⟩, ⟨.polynomial 10, [15, 79, 83, 37, 41], ⟨27, true, (166383/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (166383/1000000)⟩, ⟨16, true, (62503/250000)⟩, ⟨359, true, (73479/500000)⟩, ⟨259, true, (163937/1000000)⟩, ⟨345, true, (147783/1000000)⟩, ⟨369, true, (159377/1000000)⟩, ⟨368, true, (104911/1000000)⟩, ⟨356, true, (12029/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 69, [16, 48, 84, 47, 42], ⟨79, true, (68301/500000)⟩⟩, ⟨.polynomial 11, [16, 73, 13, 78, 54], ⟨48, true, (50001/250000)⟩⟩, ⟨.polynomial 12, [88, 70, 85, 4, 42], ⟨59, true, (14621/125000)⟩⟩, ⟨.polynomial 70, [39, 87, 77, 23, 41, 12, 66], ⟨127, true, (64481/500000)⟩⟩, ⟨.polynomial 50, [77, 1, 69, 25, 9, 88, 47], ⟨379, true, (167653/1000000)⟩⟩, ⟨.polynomial 15, [26, 84, 50, 93, 17, 87, 66], ⟨256, true, (60533/250000)⟩⟩, ⟨.polynomial 52, [22, 85, 41, 94, 43, 88, 67], ⟨267, true, (2783/20000)⟩⟩, ⟨.polynomial 16, [11, 86, 79, 89, 84, 1, 61], ⟨358, true, (157067/1000000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (157067/1000000)⟩, ⟨267, true, (2783/20000)⟩, ⟨256, true, (60533/250000)⟩, ⟨379, true, (167653/1000000)⟩, ⟨127, true, (64481/500000)⟩, ⟨59, true, (14621/125000)⟩, ⟨48, true, (50001/250000)⟩, ⟨79, true, (68301/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨358, true, (157067/1000000)⟩, ⟨267, true, (2783/20000)⟩, ⟨256, true, (60533/250000)⟩, ⟨379, true, (167653/1000000)⟩, ⟨127, true, (64481/500000)⟩, ⟨48, true, (50001/250000)⟩, ⟨79, true, (68301/500000)⟩, ⟨27, true, (166383/1000000)⟩, ⟨16, true, (62503/250000)⟩, ⟨359, true, (73479/500000)⟩, ⟨259, true, (163937/1000000)⟩, ⟨345, true, (147783/1000000)⟩, ⟨368, true, (104911/1000000)⟩, ⟨356, true, (12029/62500)⟩, ⟨346, true, (152811/1000000)⟩, ⟨169, true, (31411/100000)⟩, ⟨234, true, (5859/15625)⟩, ⟨58, true, (453347/1000000)⟩, ⟨45, true, (340061/1000000)⟩, ⟨37, true, (395117/1000000)⟩, ⟨37, false, (500291/1000000)⟩, ⟨34, true, (100537/200000)⟩, ⟨25, true, (33719/100000)⟩, ⟨35, true, (188563/250000)⟩, ⟨567, true, (77201/500000)⟩, ⟨67, true, (209117/1000000)⟩, ⟨46, true, (6523/25000)⟩, ⟨457, true, (154061/1000000)⟩, ⟨357, true, (65819/250000)⟩, ⟨568, true, (43007/200000)⟩, ⟨237, true, (157383/500000)⟩, ⟨357, false, (396789/1000000)⟩, ⟨56, false, (71461/125000)⟩, ⟨579, true, (98729/1000000)⟩, ⟨26, false, (106377/500000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 29, 30, 32, 34, 36, 37, 40, 46, 50, 51, 56, 57, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 71, [21, 57, 11, 7, 18, 30, 42], ⟨247, true, (208247/1000000)⟩⟩, ⟨.polynomial 53, [65, 28, 17, 61, 22, 58, 32], ⟨24, true, (30227/125000)⟩⟩, ⟨.polynomial 72, [10, 35, 17, 62, 61, 26, 40], ⟨157, true, (64663/500000)⟩⟩, ⟨.polynomial 24, [67, 32, 26, 59, 25, 15, 40], ⟨68, true, (343/2000)⟩⟩, ⟨.polynomial 54, [38, 36, 6], ⟨25, false, (54231/100000)⟩⟩, ⟨.polynomial 26, [12, 65, 62], ⟨25, true, (352383/1000000)⟩⟩, ⟨.polynomial 55, [68, 32, 20], ⟨34, true, (506731/1000000)⟩⟩, ⟨.polynomial 27, [49, 69, 20], ⟨56, false, (571103/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, false, (571103/1000000)⟩, ⟨34, true, (506731/1000000)⟩, ⟨25, true, (352383/1000000)⟩, ⟨25, false, (54231/100000)⟩, ⟨68, true, (343/2000)⟩, ⟨157, true, (64663/500000)⟩, ⟨24, true, (30227/125000)⟩, ⟨247, true, (208247/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [50, 27, 68], ⟨357, false, (7369/20000)⟩⟩, ⟨.polynomial 29, [71, 5, 21], ⟨38, true, (369411/1000000)⟩⟩, ⟨.polynomial 73, [48, 16, 54], ⟨67, false, (298171/1000000)⟩⟩, ⟨.polynomial 59, [69, 13, 24], ⟨235, true, (131899/250000)⟩⟩, ⟨.polynomial 60, [70, 13, 63], ⟨237, true, (6503/20000)⟩⟩, ⟨.polynomial 61, [71, 69, 25], ⟨238, true, (290911/1000000)⟩⟩, ⟨.polynomial 33, [33, 54], ⟨78, true, (96579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [10, 72, 75, 22, 5, 1, 15], ⟨378, true, (108217/500000)⟩⟩]
def state19 : List Endpoint := [⟨378, true, (108217/500000)⟩, ⟨78, true, (96579/500000)⟩, ⟨238, true, (290911/1000000)⟩, ⟨237, true, (6503/20000)⟩, ⟨235, true, (131899/250000)⟩, ⟨67, false, (298171/1000000)⟩, ⟨38, true, (369411/1000000)⟩, ⟨357, false, (7369/20000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [58, 44, 76, 35, 80, 10], ⟨27, true, (43161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [58, 70, 25, 79, 10, 72], ⟨346, true, (767/5000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 71, 26, 80, 35, 18, 65], ⟨568, true, (110369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [39, 70, 44, 81, 62, 80], ⟨46, false, (242233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [40, 71, 45, 82, 14, 57, 77], ⟨256, false, (376989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [41, 72, 46, 83, 11, 5], ⟨368, true, (108903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [42, 73, 47, 84, 40, 33, 49], ⟨456, true, (46173/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [61, 67, 29, 48, 46, 36, 32], ⟨357, true, (66437/250000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (66437/250000)⟩, ⟨456, true, (46173/250000)⟩, ⟨368, true, (108903/1000000)⟩, ⟨256, false, (376989/1000000)⟩, ⟨46, false, (242233/500000)⟩, ⟨568, true, (110369/500000)⟩, ⟨346, true, (767/5000)⟩, ⟨27, true, (43161/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 68, 30, 49, 42, 1, 73], ⟨457, true, (160267/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [63, 69, 31, 50, 42, 6, 70], ⟨578, true, (189559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [62, 4, 82, 84, 24, 19, 31], ⟨46, true, (284551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [63, 5, 83, 85, 21, 50, 44], ⟨56, true, (235953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [64, 6, 84, 86, 11, 47, 13], ⟨67, true, (230401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [65, 7, 85, 87, 86, 5, 3], ⟨567, true, (78507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 78, 34, 29, 40, 79, 76], ⟨579, true, (4023/40000)⟩⟩, ⟨.polynomial 38, [14, 91, 88], ⟨25, true, (89661/250000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (89661/250000)⟩, ⟨579, true, (4023/40000)⟩, ⟨567, true, (78507/500000)⟩, ⟨67, true, (230401/1000000)⟩, ⟨56, true, (235953/500000)⟩, ⟨46, true, (284551/1000000)⟩, ⟨578, true, (189559/1000000)⟩, ⟨457, true, (160267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨25, true, (89661/250000)⟩, ⟨579, true, (4023/40000)⟩, ⟨567, true, (78507/500000)⟩, ⟨67, true, (230401/1000000)⟩, ⟨56, true, (235953/500000)⟩, ⟨46, true, (284551/1000000)⟩, ⟨578, true, (189559/1000000)⟩, ⟨457, true, (160267/1000000)⟩, ⟨357, true, (66437/250000)⟩, ⟨368, true, (108903/1000000)⟩, ⟨256, false, (376989/1000000)⟩, ⟨46, false, (242233/500000)⟩, ⟨568, true, (110369/500000)⟩, ⟨346, true, (767/5000)⟩, ⟨378, true, (108217/500000)⟩, ⟨78, true, (96579/500000)⟩, ⟨237, true, (6503/20000)⟩, ⟨235, true, (131899/250000)⟩, ⟨67, false, (298171/1000000)⟩, ⟨357, false, (7369/20000)⟩, ⟨56, false, (571103/1000000)⟩, ⟨68, true, (343/2000)⟩, ⟨157, true, (64663/500000)⟩, ⟨379, true, (167653/1000000)⟩, ⟨359, true, (73479/500000)⟩, ⟨345, true, (147783/1000000)⟩, ⟨356, true, (12029/62500)⟩, ⟨26, false, (106377/500000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨58, false, (828521459797/1000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 24, 28, 29, 35, 41, 43, 45, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [49, 5, 13], ⟨34, true, (530951/1000000)⟩⟩, ⟨.polynomial 40, [50, 5, 27], ⟨35, true, (75737/100000)⟩⟩, ⟨.polynomial 0, [36, 49, 10], ⟨37, false, (497819/1000000)⟩⟩, ⟨.polynomial 41, [52, 6, 44], ⟨37, true, (416401/1000000)⟩⟩, ⟨.polynomial 63, [53, 25, 13], ⟨38, true, (373403/1000000)⟩⟩, ⟨.polynomial 42, [53, 52, 12], ⟨45, true, (346267/1000000)⟩⟩, ⟨.polynomial 43, [53, 9, 8], ⟨56, true, (96083/200000)⟩⟩, ⟨.polynomial 44, [54, 22, 13], ⟨58, true, (475717/1000000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (475717/1000000)⟩, ⟨56, true, (96083/200000)⟩, ⟨45, true, (346267/1000000)⟩, ⟨38, true, (373403/1000000)⟩, ⟨37, true, (416401/1000000)⟩, ⟨37, false, (497819/1000000)⟩, ⟨35, true, (75737/100000)⟩, ⟨34, true, (530951/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [39, 11, 44], ⟨79, false, (51093/250000)⟩⟩, ⟨.polynomial 4, [7, 52, 4, 34, 44], ⟨358, true, (78639/500000)⟩⟩, ⟨.polynomial 48, [59, 24, 5, 51, 7], ⟨368, true, (11019/100000)⟩⟩, ⟨.polynomial 67, [9, 51, 5, 1, 43], ⟨345, true, (30149/200000)⟩⟩, ⟨.polynomial 68, [29, 13, 57, 36, 31], ⟨259, true, (18111/100000)⟩⟩, ⟨.polynomial 75, [63, 25, 6, 57, 23], ⟨68, true, (21621/125000)⟩⟩, ⟨.polynomial 10, [10, 59, 61, 30, 33], ⟨27, true, (187173/1000000)⟩⟩, ⟨.polynomial 69, [11, 16, 62, 38, 34], ⟨79, true, (155981/1000000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (155981/1000000)⟩, ⟨27, true, (187173/1000000)⟩, ⟨68, true, (21621/125000)⟩, ⟨259, true, (18111/100000)⟩, ⟨345, true, (30149/200000)⟩, ⟨368, true, (11019/100000)⟩, ⟨358, true, (78639/500000)⟩, ⟨79, false, (51093/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [12, 17, 63, 39, 7], ⟨357, true, (281209/1000000)⟩⟩, ⟨.polynomial 76, [13, 53, 1, 58, 35], ⟨379, true, (89263/500000)⟩⟩, ⟨.polynomial 77, [34, 40, 63, 60, 37], ⟨127, true, (137601/1000000)⟩⟩, ⟨.polynomial 78, [7, 5, 59, 68, 62, 12, 30], ⟨358, true, (32779/200000)⟩⟩, ⟨.polynomial 15, [18, 64, 0, 70, 12, 66, 53], ⟨256, true, (248463/1000000)⟩⟩, ⟨.polynomial 71, [20, 66, 9, 6, 15, 37, 55], ⟨247, true, (55507/250000)⟩⟩, ⟨.polynomial 24, [73, 34, 20, 66, 22, 11, 52], ⟨68, true, (178283/1000000)⟩⟩, ⟨.polynomial 54, [50, 43, 2], ⟨25, false, (267697/500000)⟩⟩]
def state24 : List Endpoint := [⟨25, false, (267697/500000)⟩, ⟨68, true, (178283/1000000)⟩, ⟨247, true, (55507/250000)⟩, ⟨256, true, (248463/1000000)⟩, ⟨358, true, (32779/200000)⟩, ⟨127, true, (137601/1000000)⟩, ⟨379, true, (89263/500000)⟩, ⟨357, true, (281209/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨25, false, (267697/500000)⟩, ⟨68, true, (178283/1000000)⟩, ⟨247, true, (55507/250000)⟩, ⟨358, true, (32779/200000)⟩, ⟨127, true, (137601/1000000)⟩, ⟨379, true, (89263/500000)⟩, ⟨357, true, (281209/1000000)⟩, ⟨79, true, (155981/1000000)⟩, ⟨27, true, (187173/1000000)⟩, ⟨259, true, (18111/100000)⟩, ⟨368, true, (11019/100000)⟩, ⟨37, true, (416401/1000000)⟩, ⟨67, true, (230401/1000000)⟩, ⟨124, false, (217722671847/250000000000)⟩, ⟨238, false, (97812454209/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 20, 27, 52, 53, 55, 57, 58, 60, 61, 62, 63, 65, 68, 69, 70, 71, 73, 75] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 26, [8, 26, 24], ⟨25, true, (373173/1000000)⟩⟩, ⟨.polynomial 56, [18, 27, 7], ⟨37, false, (241179/500000)⟩⟩, ⟨.polynomial 29, [29, 3, 12], ⟨38, true, (381473/1000000)⟩⟩, ⟨.polynomial 79, [14, 10, 8], ⟨39, true, (187727/250000)⟩⟩, ⟨.polynomial 61, [29, 27, 14], ⟨238, true, (29619/100000)⟩⟩, ⟨.polynomial 33, [16, 21], ⟨78, true, (203563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [6, 30, 32, 14, 3, 1, 9], ⟨378, true, (224669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [24, 13, 33, 18, 35, 6], ⟨27, true, (191507/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (191507/1000000)⟩, ⟨378, true, (224669/1000000)⟩, ⟨78, true, (203563/1000000)⟩, ⟨238, true, (29619/100000)⟩, ⟨39, true, (187727/250000)⟩, ⟨38, true, (381473/1000000)⟩, ⟨37, false, (241179/500000)⟩, ⟨25, true, (373173/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [6, 30, 20, 35, 5, 1], ⟨368, true, (23373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [7, 31, 21, 36, 5, 14], ⟨369, true, (179197/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [25, 28, 17, 22, 6, 0], ⟨379, true, (579/3125)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [25, 2, 34, 36, 3, 22, 5], ⟨67, true, (247829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [25, 32, 16, 14, 21, 33, 31], ⟨579, true, (102409/1000000)⟩⟩, ⟨.polynomial 41, [40, 1, 35], ⟨37, true, (433829/1000000)⟩⟩, ⟨.polynomial 74, [29, 2, 32], ⟨79, false, (2921/15625)⟩⟩, ⟨.polynomial 69, [1, 2, 41, 4, 0], ⟨357, true, (164913/500000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (164913/500000)⟩, ⟨79, false, (2921/15625)⟩, ⟨37, true, (433829/1000000)⟩, ⟨579, true, (102409/1000000)⟩, ⟨67, true, (247829/1000000)⟩, ⟨379, true, (579/3125)⟩, ⟨369, true, (179197/1000000)⟩, ⟨368, true, (23373/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨357, true, (164913/500000)⟩, ⟨37, true, (433829/1000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 2, 33, 42] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [1, 3, 0], ⟨35, true, (171331/200000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (171331/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 3) (low := (171331/200000)) (high := (856567/1000000))
    hstate27 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmpmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmppmpp
