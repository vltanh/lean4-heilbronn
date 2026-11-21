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

/-! The scalar contradiction of the BC/SH route Rpmmpmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmppmpm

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨158, false, (743152166311/1000000000000)⟩, ⟨149, false, (452919/1000000)⟩, ⟨145, false, (452919/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (53830779063/62500000000)⟩, ⟨289, false, (875317/1000000)⟩, ⟨128, false, (51921516099/62500000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨125, false, (24939068771/31250000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨45, false, (160790123829/250000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨469, true, (2162003431163/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (34005260187/250000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨349, true, (3034930364139/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (49194617377/200000000000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (176350878309/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (3953397067229/11000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (416945183089/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (26612080921/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (743152166311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((743152166311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (452919/1000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,1) true (53830779063/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((53830779063/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875317/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875317/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51921516099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51921516099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (49209903703/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((49209903703/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (24939068771/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((24939068771/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (567484642123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((567484642123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (159721058001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((159721058001/250000000000))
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
    cap_seed hs (2,3,4) true (156726920557/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((156726920557/250000000000))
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
    cap_seed hs (0,4,1) true (372931/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((372931/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160790123829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160790123829/250000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,9) true (3034930364139/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-3034930364139/11000000000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (176350878309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-176350878309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (3953397067229/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-3953397067229/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (547081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-547081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (416945183089/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-416945183089/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (-1,[469, 23]), (1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (-1,[569, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 5 1 8 9
def clause : Clause := [[(-1,[158, 679]), (1,[189, 567]), (-1,[589, 167]), (-1,[159, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,9,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 9 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,9,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 35], ⟨567, false, (256717/1000000)⟩⟩, ⟨.polynomial 1, [20, 68, 61], ⟨357, false, (484567/1000000)⟩⟩, ⟨.polynomial 2, [69, 60, 67, 62, 21], ⟨79, true, (105641/1000000)⟩⟩, ⟨.polynomial 3, [69, 61, 68, 62, 22], ⟨89, true, (73621/200000)⟩⟩, ⟨.polynomial 4, [78, 53, 76, 55, 10], ⟨24, true, (107483/500000)⟩⟩, ⟨.polynomial 5, [56, 50, 55, 51, 14], ⟨126, true, (147457/1000000)⟩⟩, ⟨.polynomial 6, [76, 47, 72, 50, 26], ⟨358, true, (130913/1000000)⟩⟩, ⟨.polynomial 7, [78, 45, 75, 50, 25], ⟨346, true, (70809/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (70809/500000)⟩, ⟨358, true, (130913/1000000)⟩, ⟨126, true, (147457/1000000)⟩, ⟨24, true, (107483/500000)⟩, ⟨89, true, (73621/200000)⟩, ⟨79, true, (105641/1000000)⟩, ⟨357, false, (484567/1000000)⟩, ⟨567, false, (256717/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 48, 73, 49, 28], ⟨389, true, (177187/1000000)⟩⟩, ⟨.polynomial 9, [79, 47, 77, 48, 27], ⟨356, true, (183693/1000000)⟩⟩, ⟨.polynomial 10, [79, 3, 76, 49, 29], ⟨138, true, (113811/500000)⟩⟩, ⟨.polynomial 11, [79, 47, 76, 49, 29], ⟨369, true, (35409/250000)⟩⟩, ⟨.polynomial 12, [56, 39, 51, 43, 14], ⟨359, true, (29213/200000)⟩⟩, ⟨.polynomial 13, [80, 60, 73, 65, 11], ⟨27, true, (107093/1000000)⟩⟩, ⟨.polynomial 14, [79, 41, 70, 1, 17], ⟨59, true, (56613/500000)⟩⟩, ⟨.polynomial 15, [80, 36, 12, 3, 28], ⟨379, true, (150641/1000000)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (150641/1000000)⟩, ⟨59, true, (56613/500000)⟩, ⟨27, true, (107093/1000000)⟩, ⟨359, true, (29213/200000)⟩, ⟨369, true, (35409/250000)⟩, ⟨138, true, (113811/500000)⟩, ⟨356, true, (183693/1000000)⟩, ⟨389, true, (177187/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 39, 45, 43, 17], ⟨569, true, (48823/500000)⟩⟩, ⟨.polynomial 17, [67, 82, 46, 92, 65, 85, 37], ⟨269, true, (145543/1000000)⟩⟩, ⟨.polynomial 18, [87, 68, 56, 13, 86, 69, 30], ⟨16, true, (38609/250000)⟩⟩, ⟨.polynomial 19, [63, 92, 83, 72, 89, 69, 39], ⟨256, true, (129997/1000000)⟩⟩, ⟨.polynomial 20, [70, 9, 65, 63, 69, 58, 30], ⟨468, true, (153383/1000000)⟩⟩, ⟨.polynomial 21, [42, 60, 47, 59, 4, 58, 24], ⟨567, true, (102241/1000000)⟩⟩, ⟨.polynomial 22, [89, 53, 6, 86, 19, 66, 38], ⟨457, true, (101269/1000000)⟩⟩, ⟨.polynomial 23, [4, 49, 46, 83, 79, 1, 36], ⟨157, true, (11799/125000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (11799/125000)⟩, ⟨457, true, (101269/1000000)⟩, ⟨567, true, (102241/1000000)⟩, ⟨468, true, (153383/1000000)⟩, ⟨256, true, (129997/1000000)⟩, ⟨16, true, (38609/250000)⟩, ⟨269, true, (145543/1000000)⟩, ⟨569, true, (48823/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 47, 15, 5, 20, 62, 40], ⟨168, true, (42467/250000)⟩⟩, ⟨.polynomial 25, [91, 46, 16, 80, 21, 60, 41], ⟨678, true, (23347/250000)⟩⟩, ⟨.polynomial 26, [65, 47, 53, 61, 13, 50, 29], ⟨567, true, (108767/1000000)⟩⟩, ⟨.polynomial 27, [55, 48, 52, 51, 54, 1, 26], ⟨189, true, (35109/200000)⟩⟩, ⟨.polynomial 28, [68, 82, 89, 62, 93, 7, 48], ⟨689, true, (197889/1000000)⟩⟩, ⟨.polynomial 29, [99, 50, 89, 17, 96, 12, 42], ⟨357, true, (49717/250000)⟩⟩, ⟨.polynomial 30, [16, 90, 77], ⟨25, true, (293093/1000000)⟩⟩, ⟨.polynomial 31, [50, 99, 21], ⟨56, false, (289937/500000)⟩⟩]
def state3 : List Endpoint := [⟨56, false, (289937/500000)⟩, ⟨25, true, (293093/1000000)⟩, ⟨357, true, (49717/250000)⟩, ⟨689, true, (197889/1000000)⟩, ⟨189, true, (35109/200000)⟩, ⟨567, true, (108767/1000000)⟩, ⟨678, true, (23347/250000)⟩, ⟨168, true, (42467/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [100, 13, 70], ⟨13, true, (85109/250000)⟩⟩, ⟨.polynomial 33, [95, 93, 10], ⟨45, true, (287269/1000000)⟩⟩, ⟨.polynomial 34, [84, 79, 13], ⟨248, true, (339383/1000000)⟩⟩, ⟨.polynomial 35, [29, 80, 10], ⟨128, true, (16413/40000)⟩⟩, ⟨.polynomial 36, [81, 18, 7], ⟨289, true, (27277/62500)⟩⟩, ⟨.polynomial 37, [74, 21, 59], ⟨139, true, (336641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [57, 8, 98, 105, 103, 23], ⟨79, true, (112229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [57, 77, 20, 107, 104, 1], ⟨369, true, (150027/1000000)⟩⟩]
def state4 : List Endpoint := [⟨369, true, (150027/1000000)⟩, ⟨79, true, (112229/1000000)⟩, ⟨139, true, (336641/1000000)⟩, ⟨289, true, (27277/62500)⟩, ⟨128, true, (16413/40000)⟩, ⟨248, true, (339383/1000000)⟩, ⟨45, true, (287269/1000000)⟩, ⟨13, true, (85109/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 78, 21, 108, 6, 84, 73], ⟨456, true, (159829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 79, 22, 109, 100, 34, 69], ⟨568, true, (196899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [58, 26, 3, 109, 8, 86, 73], ⟨457, true, (67773/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [58, 0, 103, 105, 97, 22, 1], ⟨678, true, (58377/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [12, 17, 99, 104, 100, 71, 67], ⟨179, true, (12283/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [58, 66, 6, 100, 115, 35, 32], ⟨357, true, (250619/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [59, 67, 7, 101, 111, 6], ⟨379, true, (154193/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [60, 68, 8, 102, 13, 6, 78], ⟨457, true, (141443/1000000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (141443/1000000)⟩, ⟨379, true, (154193/1000000)⟩, ⟨357, true, (250619/1000000)⟩, ⟨179, true, (12283/100000)⟩, ⟨678, true, (58377/500000)⟩, ⟨457, true, (67773/500000)⟩, ⟨568, true, (196899/1000000)⟩, ⟨456, true, (159829/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨457, true, (141443/1000000)⟩, ⟨379, true, (154193/1000000)⟩, ⟨357, true, (250619/1000000)⟩, ⟨179, true, (12283/100000)⟩, ⟨678, true, (58377/500000)⟩, ⟨289, true, (27277/62500)⟩, ⟨128, true, (16413/40000)⟩, ⟨248, true, (339383/1000000)⟩, ⟨13, true, (85109/250000)⟩, ⟨56, false, (289937/500000)⟩, ⟨25, true, (293093/1000000)⟩, ⟨189, true, (35109/200000)⟩, ⟨168, true, (42467/250000)⟩, ⟨157, true, (11799/125000)⟩, ⟨256, true, (129997/1000000)⟩, ⟨269, true, (145543/1000000)⟩, ⟨59, true, (56613/500000)⟩, ⟨27, true, (107093/1000000)⟩, ⟨359, true, (29213/200000)⟩, ⟨356, true, (183693/1000000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨346, true, (70809/500000)⟩, ⟨126, true, (147457/1000000)⟩, ⟨567, false, (256717/1000000)⟩, ⟨158, false, (743152166311/1000000000000)⟩, ⟨134, false, (53830779063/62500000000)⟩, ⟨289, false, (875317/1000000)⟩, ⟨128, false, (51921516099/62500000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨125, false, (24939068771/31250000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨235, false, (182971/250000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨38, false, (261445609281/500000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨349, true, (3034930364139/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (49194617377/200000000000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (26612080921/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 11, 12, 13, 15, 16, 17, 20, 23, 24, 28, 30, 33, 34, 35, 38, 39, 40, 42, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 72, 73, 75, 76, 78, 79, 80, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 98, 99, 101, 102, 104, 105, 108, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [33, 21, 60, 62, 76, 8, 68], ⟨16, true, (157299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 22, 61, 63, 18, 72, 68], ⟨67, true, (1934/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 23, 62, 64, 61, 4, 2], ⟨567, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [35, 22, 17, 65, 10, 57, 51], ⟨468, true, (77419/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [35, 55, 26, 66, 9, 24, 15], ⟨689, true, (2139/10000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [35, 1, 63, 65, 66, 11], ⟨126, true, (1569/10000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,8, false⟩, [36, 2, 64, 66, 34, 54], ⟨568, false, (128513/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [33, 2, 22, 65, 36, 31, 51], ⟨156, false, (694251/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, false, (694251/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨126, true, (1569/10000)⟩, ⟨689, true, (2139/10000)⟩, ⟨468, true, (77419/500000)⟩, ⟨567, true, (7723/62500)⟩, ⟨67, true, (1934/15625)⟩, ⟨16, true, (157299/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [33, 54, 58, 63, 26, 55, 52], ⟨579, true, (98729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [1, 51, 6, 22, 19, 85, 84], ⟨27, true, (119803/1000000)⟩⟩, ⟨.polynomial 38, [79, 47], ⟨89, true, (258/625)⟩⟩, ⟨.polynomial 0, [60, 8], ⟨35, true, (361709/500000)⟩⟩, ⟨.polynomial 39, [2, 78, 71], ⟨25, true, (305803/1000000)⟩⟩, ⟨.polynomial 1, [52, 79, 15], ⟨37, false, (128237/250000)⟩⟩, ⟨.polynomial 40, [86, 13, 65], ⟨13, true, (343299/1000000)⟩⟩, ⟨.polynomial 41, [87, 13, 64], ⟨37, true, (19361/62500)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (19361/62500)⟩, ⟨13, true, (343299/1000000)⟩, ⟨37, false, (128237/250000)⟩, ⟨25, true, (305803/1000000)⟩, ⟨35, true, (361709/500000)⟩, ⟨89, true, (258/625)⟩, ⟨27, true, (119803/1000000)⟩, ⟨579, true, (98729/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [83, 82, 16], ⟨45, true, (327443/1000000)⟩⟩, ⟨.polynomial 43, [77, 75, 13], ⟨248, true, (170419/500000)⟩⟩, ⟨.polynomial 44, [12, 76, 30], ⟨128, true, (52471/125000)⟩⟩, ⟨.polynomial 45, [69, 20, 22], ⟨139, true, (370023/1000000)⟩⟩, ⟨.polynomial 46, [62, 23, 61], ⟨169, true, (30883/100000)⟩⟩, ⟨.polynomial 47, [98, 87, 8, 5, 60], ⟨27, true, (12069/100000)⟩⟩, ⟨.polynomial 48, [95, 38, 91, 5, 61], ⟨49, true, (321581/1000000)⟩⟩, ⟨.polynomial 2, [7, 39, 92, 89, 62], ⟨79, true, (116297/1000000)⟩⟩]
def state8 : List Endpoint := [⟨79, true, (116297/1000000)⟩, ⟨49, true, (321581/1000000)⟩, ⟨27, true, (12069/100000)⟩, ⟨169, true, (30883/100000)⟩, ⟨139, true, (370023/1000000)⟩, ⟨128, true, (52471/125000)⟩, ⟨248, true, (170419/500000)⟩, ⟨45, true, (327443/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [100, 6, 98, 85, 51], ⟨24, true, (221889/1000000)⟩⟩, ⟨.polynomial 5, [86, 83, 85, 6, 55], ⟨126, true, (9903/62500)⟩⟩, ⟨.polynomial 6, [14, 80, 96, 83, 66], ⟨358, true, (67169/500000)⟩⟩, ⟨.polynomial 9, [15, 78, 99, 79, 65], ⟨356, true, (7519/40000)⟩⟩, ⟨.polynomial 10, [13, 1, 98, 80, 67], ⟨138, true, (119411/500000)⟩⟩, ⟨.polynomial 11, [101, 9, 98, 80, 67], ⟨369, true, (77443/500000)⟩⟩, ⟨.polynomial 49, [79, 46, 71, 18, 0, 96, 39], ⟨379, true, (159021/1000000)⟩⟩, ⟨.polynomial 18, [16, 91, 82, 6, 103, 92, 64], ⟨16, true, (165001/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (165001/1000000)⟩, ⟨379, true, (159021/1000000)⟩, ⟨369, true, (77443/500000)⟩, ⟨138, true, (119411/500000)⟩, ⟨356, true, (7519/40000)⟩, ⟨358, true, (67169/500000)⟩, ⟨126, true, (9903/62500)⟩, ⟨24, true, (221889/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (165001/1000000)⟩, ⟨379, true, (159021/1000000)⟩, ⟨138, true, (119411/500000)⟩, ⟨356, true, (7519/40000)⟩, ⟨126, true, (9903/62500)⟩, ⟨79, true, (116297/1000000)⟩, ⟨49, true, (321581/1000000)⟩, ⟨27, true, (12069/100000)⟩, ⟨169, true, (30883/100000)⟩, ⟨139, true, (370023/1000000)⟩, ⟨248, true, (170419/500000)⟩, ⟨45, true, (327443/1000000)⟩, ⟨37, true, (19361/62500)⟩, ⟨13, true, (343299/1000000)⟩, ⟨37, false, (128237/250000)⟩, ⟨35, true, (361709/500000)⟩, ⟨89, true, (258/625)⟩, ⟨579, true, (98729/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨689, true, (2139/10000)⟩, ⟨567, true, (7723/62500)⟩, ⟨67, true, (1934/15625)⟩, ⟨457, true, (141443/1000000)⟩, ⟨357, true, (250619/1000000)⟩, ⟨678, true, (58377/500000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨346, true, (70809/500000)⟩, ⟨567, false, (256717/1000000)⟩, ⟨158, false, (743152166311/1000000000000)⟩, ⟨289, false, (875317/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨125, false, (24939068771/31250000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (298188350581/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨349, true, (3034930364139/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 29, 30, 32, 34, 36, 48, 50, 52, 53, 55, 56, 58, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [58, 72, 11, 63, 15, 61, 42], ⟨256, true, (139063/1000000)⟩⟩, ⟨.polynomial 50, [56, 73, 7, 64, 70, 62, 43], ⟨269, true, (7519/50000)⟩⟩, ⟨.polynomial 20, [63, 4, 61, 59, 12, 55, 37], ⟨468, true, (32803/200000)⟩⟩, ⟨.polynomial 51, [16, 20, 12, 70, 68, 26, 42], ⟨157, true, (55803/500000)⟩⟩, ⟨.polynomial 24, [74, 12, 31, 4, 20, 57, 43], ⟨168, true, (187351/1000000)⟩⟩, ⟨.polynomial 27, [52, 48, 50, 49, 51, 29, 34], ⟨189, true, (18401/100000)⟩⟩, ⟨.polynomial 30, [13, 73, 66], ⟨25, true, (30669/100000)⟩⟩, ⟨.polynomial 31, [48, 78, 10], ⟨56, false, (71949/125000)⟩⟩]
def state10 : List Endpoint := [⟨56, false, (71949/125000)⟩, ⟨25, true, (30669/100000)⟩, ⟨189, true, (18401/100000)⟩, ⟨168, true, (187351/1000000)⟩, ⟨157, true, (55803/500000)⟩, ⟨468, true, (32803/200000)⟩, ⟨269, true, (7519/50000)⟩, ⟨256, true, (139063/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [79, 8, 61], ⟨13, true, (351001/1000000)⟩⟩, ⟨.polynomial 52, [72, 8, 12], ⟨235, true, (210019/500000)⟩⟩, ⟨.polynomial 34, [71, 69, 7], ⟨248, true, (70003/200000)⟩⟩, ⟨.polynomial 35, [15, 70, 6], ⟨128, true, (438799/1000000)⟩⟩, ⟨.polynomial 36, [71, 10, 31], ⟨289, true, (1429/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [54, 36, 80, 25, 87, 6], ⟨27, true, (121011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 65, 35, 85, 25, 72, 36], ⟨456, true, (35129/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 35, 36, 82, 80, 61, 23], ⟨179, true, (1998/15625)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (1998/15625)⟩, ⟨456, true, (35129/200000)⟩, ⟨27, true, (121011/1000000)⟩, ⟨289, true, (1429/3125)⟩, ⟨128, true, (438799/1000000)⟩, ⟨248, true, (70003/200000)⟩, ⟨235, true, (210019/500000)⟩, ⟨13, true, (351001/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [53, 59, 21, 37, 31, 19, 42], ⟨357, true, (64259/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 60, 22, 38, 28, 2, 66], ⟨457, true, (76261/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 46, 79, 81, 11, 33, 29], ⟨56, true, (371589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 47, 80, 82, 5, 31, 87], ⟨67, true, (26297/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 48, 81, 83, 80, 3, 2], ⟨567, true, (31541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 74, 25, 84, 8, 48, 15], ⟨689, true, (27369/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [56, 19, 81, 83, 84, 10], ⟨126, true, (161567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [54, 1, 21, 82, 56, 53, 69], ⟨156, false, (173487/250000)⟩⟩]
def state12 : List Endpoint := [⟨156, false, (173487/250000)⟩, ⟨126, true, (161567/1000000)⟩, ⟨689, true, (27369/125000)⟩, ⟨567, true, (31541/250000)⟩, ⟨67, true, (26297/200000)⟩, ⟨56, true, (371589/1000000)⟩, ⟨457, true, (76261/500000)⟩, ⟨357, true, (64259/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, false, (173487/250000)⟩, ⟨126, true, (161567/1000000)⟩, ⟨567, true, (31541/250000)⟩, ⟨67, true, (26297/200000)⟩, ⟨56, true, (371589/1000000)⟩, ⟨457, true, (76261/500000)⟩, ⟨357, true, (64259/250000)⟩, ⟨179, true, (1998/15625)⟩, ⟨248, true, (70003/200000)⟩, ⟨235, true, (210019/500000)⟩, ⟨13, true, (351001/1000000)⟩, ⟨25, true, (30669/100000)⟩, ⟨168, true, (187351/1000000)⟩, ⟨157, true, (55803/500000)⟩, ⟨379, true, (159021/1000000)⟩, ⟨89, true, (258/625)⟩, ⟨579, true, (98729/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨346, true, (70809/500000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 13, 14, 15, 17, 19, 20, 25, 40, 41, 42, 49, 50, 51, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [0, 33, 2, 13, 11, 59, 58], ⟨27, true, (121637/1000000)⟩⟩, ⟨.polynomial 0, [39, 3], ⟨35, true, (363007/500000)⟩⟩, ⟨.polynomial 39, [1, 55, 48], ⟨25, true, (307637/1000000)⟩⟩, ⟨.polynomial 53, [33, 60, 7], ⟨356, false, (195989/500000)⟩⟩, ⟨.polynomial 1, [34, 57, 10], ⟨37, false, (506531/1000000)⟩⟩, ⟨.polynomial 41, [62, 8, 43], ⟨37, true, (63497/200000)⟩⟩, ⟨.polynomial 42, [60, 59, 11], ⟨45, true, (169261/500000)⟩⟩, ⟨.polynomial 44, [8, 52, 19], ⟨128, true, (220959/500000)⟩⟩]
def state13 : List Endpoint := [⟨128, true, (220959/500000)⟩, ⟨45, true, (169261/500000)⟩, ⟨37, true, (63497/200000)⟩, ⟨37, false, (506531/1000000)⟩, ⟨356, false, (195989/500000)⟩, ⟨25, true, (307637/1000000)⟩, ⟨35, true, (363007/500000)⟩, ⟨27, true, (121637/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 45, [47, 22, 15], ⟨139, true, (379893/1000000)⟩⟩, ⟨.polynomial 54, [22, 11, 42], ⟨156, true, (33077/100000)⟩⟩, ⟨.polynomial 46, [43, 17, 42], ⟨169, true, (19617/62500)⟩⟩, ⟨.polynomial 47, [71, 64, 8, 5, 41], ⟨27, true, (62061/500000)⟩⟩, ⟨.polynomial 55, [10, 63, 22, 30, 40], ⟨15, true, (130669/1000000)⟩⟩, ⟨.polynomial 2, [7, 31, 68, 66, 43], ⟨79, true, (29329/250000)⟩⟩, ⟨.polynomial 5, [62, 59, 61, 6, 37], ⟨126, true, (81039/500000)⟩⟩, ⟨.polynomial 6, [13, 57, 71, 59, 46], ⟨358, true, (1683/12500)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (1683/12500)⟩, ⟨126, true, (81039/500000)⟩, ⟨79, true, (29329/250000)⟩, ⟨15, true, (130669/1000000)⟩, ⟨27, true, (62061/500000)⟩, ⟨169, true, (19617/62500)⟩, ⟨156, true, (33077/100000)⟩, ⟨139, true, (379893/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 9, [14, 56, 73, 57, 45], ⟨356, true, (188353/1000000)⟩⟩, ⟨.polynomial 10, [27, 1, 73, 58, 47], ⟨138, true, (240153/1000000)⟩⟩, ⟨.polynomial 56, [15, 62, 11, 27, 48], ⟨245, true, (54379/250000)⟩⟩, ⟨.polynomial 57, [76, 9, 23, 59, 15], ⟨16, true, (2083/12500)⟩⟩, ⟨.polynomial 58, [1, 70, 57, 78, 28, 24, 42], ⟨46, true, (25233/125000)⟩⟩, ⟨.polynomial 19, [65, 79, 14, 70, 19, 68, 52], ⟨256, true, (28131/200000)⟩⟩, ⟨.polynomial 20, [69, 4, 67, 65, 30, 62, 46], ⟨468, true, (33109/200000)⟩⟩, ⟨.polynomial 51, [33, 39, 14, 76, 74, 29, 51], ⟨157, true, (114377/1000000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (114377/1000000)⟩, ⟨468, true, (33109/200000)⟩, ⟨256, true, (28131/200000)⟩, ⟨46, true, (25233/125000)⟩, ⟨16, true, (2083/12500)⟩, ⟨245, true, (54379/250000)⟩, ⟨138, true, (240153/1000000)⟩, ⟨356, true, (188353/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [80, 13, 44, 4, 39, 64, 52], ⟨168, true, (189419/1000000)⟩⟩, ⟨.polynomial 30, [13, 78, 71], ⟨25, true, (155061/500000)⟩⟩, ⟨.polynomial 59, [83, 5, 47], ⟨34, true, (218241/500000)⟩⟩, ⟨.polynomial 31, [57, 84, 10], ⟨56, false, (287607/500000)⟩⟩, ⟨.polynomial 60, [58, 22, 81], ⟨357, false, (223041/500000)⟩⟩, ⟨.polynomial 32, [86, 9, 69], ⟨13, true, (1102/3125)⟩⟩, ⟨.polynomial 52, [79, 8, 13], ⟨235, true, (52751/125000)⟩⟩, ⟨.polynomial 34, [78, 76, 8], ⟨248, true, (70309/200000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (70309/200000)⟩, ⟨235, true, (52751/125000)⟩, ⟨13, true, (1102/3125)⟩, ⟨357, false, (223041/500000)⟩, ⟨56, false, (287607/500000)⟩, ⟨34, true, (218241/500000)⟩, ⟨25, true, (155061/500000)⟩, ⟨168, true, (189419/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [17, 77, 7], ⟨128, true, (444497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [63, 16, 37, 90, 3, 20], ⟨16, true, (83583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [64, 40, 87, 28, 94, 8], ⟨27, true, (125043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 75, 1, 92, 8, 78], ⟨346, true, (71587/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [31, 74, 39, 93, 29, 80, 41], ⟨456, true, (4523/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 72, 89, 91, 95, 84, 22], ⟨267, true, (101613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 40, 41, 91, 89, 72, 27], ⟨179, true, (12871/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [65, 71, 25, 42, 37, 22, 58], ⟨357, true, (257659/1000000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (257659/1000000)⟩, ⟨179, true, (12871/100000)⟩, ⟨267, true, (101613/1000000)⟩, ⟨456, true, (4523/25000)⟩, ⟨346, true, (71587/500000)⟩, ⟨27, true, (125043/1000000)⟩, ⟨16, true, (83583/500000)⟩, ⟨128, true, (444497/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (257659/1000000)⟩, ⟨179, true, (12871/100000)⟩, ⟨267, true, (101613/1000000)⟩, ⟨456, true, (4523/25000)⟩, ⟨346, true, (71587/500000)⟩, ⟨27, true, (125043/1000000)⟩, ⟨16, true, (83583/500000)⟩, ⟨128, true, (444497/1000000)⟩, ⟨248, true, (70309/200000)⟩, ⟨235, true, (52751/125000)⟩, ⟨357, false, (223041/500000)⟩, ⟨25, true, (155061/500000)⟩, ⟨168, true, (189419/1000000)⟩, ⟨157, true, (114377/1000000)⟩, ⟨468, true, (33109/200000)⟩, ⟨256, true, (28131/200000)⟩, ⟨46, true, (25233/125000)⟩, ⟨79, true, (29329/250000)⟩, ⟨45, true, (169261/500000)⟩, ⟨37, true, (63497/200000)⟩, ⟨35, true, (363007/500000)⟩, ⟨67, true, (26297/200000)⟩, ⟨89, true, (258/625)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 26, 33, 34, 38, 43, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [31, 37, 17, 21, 18, 3, 41], ⟨457, true, (155807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [31, 5, 52, 54, 12, 21, 19], ⟨56, true, (376031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 6, 53, 55, 7, 21, 60], ⟨67, true, (133619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [33, 7, 54, 56, 53, 3, 2], ⟨567, true, (126743/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [32, 18, 53, 55, 56, 11], ⟨126, true, (13/80)⟩⟩, ⟨.polynomial 0, [48, 1], ⟨35, true, (726593/1000000)⟩⟩, ⟨.polynomial 39, [11, 63, 56], ⟨25, true, (311043/1000000)⟩⟩, ⟨.polynomial 61, [68, 23, 11], ⟨34, true, (219019/500000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (219019/500000)⟩, ⟨25, true, (311043/1000000)⟩, ⟨35, true, (726593/1000000)⟩, ⟨126, true, (13/80)⟩, ⟨567, true, (126743/1000000)⟩, ⟨67, true, (133619/1000000)⟩, ⟨56, true, (376031/1000000)⟩, ⟨457, true, (155807/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [43, 69, 6], ⟨356, false, (24221/62500)⟩⟩, ⟨.polynomial 1, [44, 66, 9], ⟨37, false, (126477/250000)⟩⟩, ⟨.polynomial 40, [71, 16, 54], ⟨13, true, (176583/500000)⟩⟩, ⟨.polynomial 41, [72, 8, 54], ⟨37, true, (319619/1000000)⟩⟩, ⟨.polynomial 42, [70, 69, 11], ⟨45, true, (341807/1000000)⟩⟩, ⟨.polynomial 62, [66, 15, 56], ⟨237, true, (287613/1000000)⟩⟩, ⟨.polynomial 44, [9, 63, 26], ⟨128, true, (444919/1000000)⟩⟩, ⟨.polynomial 54, [28, 11, 53], ⟨156, true, (8353/25000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (8353/25000)⟩, ⟨128, true, (444919/1000000)⟩, ⟨237, true, (287613/1000000)⟩, ⟨45, true, (341807/1000000)⟩, ⟨37, true, (319619/1000000)⟩, ⟨13, true, (176583/500000)⟩, ⟨37, false, (126477/250000)⟩, ⟨356, false, (24221/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [54, 17, 53], ⟨169, true, (31471/100000)⟩⟩, ⟨.polynomial 55, [11, 72, 6, 41, 50], ⟨15, true, (131033/1000000)⟩⟩, ⟨.polynomial 2, [6, 42, 77, 75, 53], ⟨79, true, (58799/500000)⟩⟩, ⟨.polynomial 5, [71, 68, 70, 4, 47], ⟨126, true, (16257/100000)⟩⟩, ⟨.polynomial 6, [14, 66, 80, 68, 56], ⟨358, true, (33677/250000)⟩⟩, ⟨.polynomial 7, [13, 65, 82, 68, 55], ⟨346, true, (717/5000)⟩⟩, ⟨.polynomial 9, [16, 66, 83, 67, 56], ⟨356, true, (94219/500000)⟩⟩, ⟨.polynomial 10, [12, 2, 83, 68, 58], ⟨138, true, (120261/500000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (120261/500000)⟩, ⟨356, true, (94219/500000)⟩, ⟨346, true, (717/5000)⟩, ⟨358, true, (33677/250000)⟩, ⟨126, true, (16257/100000)⟩, ⟨79, true, (58799/500000)⟩, ⟨15, true, (131033/1000000)⟩, ⟨169, true, (31471/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [17, 72, 11, 33, 59], ⟨245, true, (220483/1000000)⟩⟩, ⟨.polynomial 63, [23, 74, 79, 40, 48], ⟨26, true, (23369/250000)⟩⟩, ⟨.polynomial 57, [87, 10, 24, 70, 17], ⟨16, true, (8521/50000)⟩⟩, ⟨.polynomial 13, [15, 77, 84, 13, 37], ⟨27, true, (31649/250000)⟩⟩, ⟨.polynomial 58, [3, 82, 70, 2, 36, 26, 55], ⟨46, true, (12811/62500)⟩⟩, ⟨.polynomial 19, [77, 3, 16, 82, 23, 80, 65], ⟨256, true, (141191/1000000)⟩⟩, ⟨.polynomial 20, [81, 6, 79, 77, 38, 74, 59], ⟨468, true, (165821/1000000)⟩⟩, ⟨.polynomial 24, [91, 14, 57, 4, 53, 75, 64], ⟨168, true, (190519/1000000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (190519/1000000)⟩, ⟨468, true, (165821/1000000)⟩, ⟨256, true, (141191/1000000)⟩, ⟨46, true, (12811/62500)⟩, ⟨27, true, (31649/250000)⟩, ⟨16, true, (8521/50000)⟩, ⟨26, true, (23369/250000)⟩, ⟨245, true, (220483/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨168, true, (190519/1000000)⟩, ⟨468, true, (165821/1000000)⟩, ⟨256, true, (141191/1000000)⟩, ⟨46, true, (12811/62500)⟩, ⟨27, true, (31649/250000)⟩, ⟨16, true, (8521/50000)⟩, ⟨26, true, (23369/250000)⟩, ⟨356, true, (94219/500000)⟩, ⟨346, true, (717/5000)⟩, ⟨126, true, (16257/100000)⟩, ⟨79, true, (58799/500000)⟩, ⟨15, true, (131033/1000000)⟩, ⟨169, true, (31471/100000)⟩, ⟨45, true, (341807/1000000)⟩, ⟨37, true, (319619/1000000)⟩, ⟨37, false, (126477/250000)⟩, ⟨35, true, (726593/1000000)⟩, ⟨567, true, (126743/1000000)⟩, ⟨67, true, (133619/1000000)⟩, ⟨56, true, (376031/1000000)⟩, ⟨457, true, (155807/1000000)⟩, ⟨357, true, (257659/1000000)⟩, ⟨89, true, (258/625)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15, 19, 20, 22, 26, 28, 29, 30, 31, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [4, 57, 50], ⟨25, true, (78149/250000)⟩⟩, ⟨.polynomial 59, [62, 4, 9], ⟨34, true, (13793/31250)⟩⟩, ⟨.polynomial 31, [37, 63, 9], ⟨56, false, (575129/1000000)⟩⟩, ⟨.polynomial 60, [38, 17, 60], ⟨357, false, (110987/250000)⟩⟩, ⟨.polynomial 32, [65, 9, 48], ⟨13, true, (17821/50000)⟩⟩, ⟨.polynomial 52, [58, 7, 12], ⟨235, true, (422629/1000000)⟩⟩, ⟨.polynomial 34, [57, 55, 7], ⟨248, true, (351821/1000000)⟩⟩, ⟨.polynomial 35, [16, 56, 7], ⟨128, true, (446089/1000000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (446089/1000000)⟩, ⟨248, true, (351821/1000000)⟩, ⟨235, true, (422629/1000000)⟩, ⟨13, true, (17821/50000)⟩, ⟨357, false, (110987/250000)⟩, ⟨56, false, (575129/1000000)⟩, ⟨34, true, (13793/31250)⟩, ⟨25, true, (78149/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [43, 15, 27, 69, 3, 19], ⟨16, true, (85347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [44, 16, 28, 70, 42, 34], ⟨369, false, (88881/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [45, 31, 67, 24, 73, 9], ⟨27, true, (126739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [45, 55, 2, 72, 9, 58], ⟨346, true, (71943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [27, 55, 30, 73, 25, 60, 32], ⟨456, true, (91087/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 53, 69, 71, 19, 64, 22], ⟨267, true, (101733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 31, 32, 71, 69, 53, 26], ⟨179, true, (128851/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [46, 52, 25, 33, 31, 22, 40], ⟨357, true, (128901/500000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (128901/500000)⟩, ⟨179, true, (128851/1000000)⟩, ⟨267, true, (101733/1000000)⟩, ⟨456, true, (91087/500000)⟩, ⟨346, true, (71943/500000)⟩, ⟨27, true, (126739/1000000)⟩, ⟨369, false, (88881/250000)⟩, ⟨16, true, (85347/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 53, 26, 34, 29, 3, 57], ⟨457, true, (19589/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 5, 68, 70, 16, 33, 30], ⟨56, true, (47293/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 6, 69, 71, 7, 32, 76], ⟨67, true, (134361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 7, 70, 72, 69, 3, 2], ⟨567, true, (126899/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [48, 21, 69, 71, 72, 12], ⟨126, true, (162761/1000000)⟩⟩, ⟨.polynomial 0, [64, 1], ⟨35, true, (726749/1000000)⟩⟩, ⟨.polynomial 39, [11, 79, 72], ⟨25, true, (312739/1000000)⟩⟩, ⟨.polynomial 61, [84, 26, 11], ⟨34, true, (220931/500000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (220931/500000)⟩, ⟨25, true, (312739/1000000)⟩, ⟨35, true, (726749/1000000)⟩, ⟨126, true, (162761/1000000)⟩, ⟨567, true, (126899/1000000)⟩, ⟨67, true, (134361/1000000)⟩, ⟨56, true, (47293/125000)⟩, ⟨457, true, (19589/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [59, 81, 8], ⟨37, false, (101153/200000)⟩⟩, ⟨.polynomial 40, [86, 16, 69], ⟨13, true, (178347/500000)⟩⟩, ⟨.polynomial 41, [87, 7, 69], ⟨37, true, (320361/1000000)⟩⟩, ⟨.polynomial 42, [85, 84, 10], ⟨45, true, (42839/125000)⟩⟩, ⟨.polynomial 64, [9, 38, 65], ⟨69, true, (344959/1000000)⟩⟩, ⟨.polynomial 62, [82, 15, 72], ⟨237, true, (287733/1000000)⟩⟩, ⟨.polynomial 44, [9, 79, 30], ⟨128, true, (11157/25000)⟩⟩, ⟨.polynomial 46, [69, 16, 68], ⟨169, true, (314851/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (314851/1000000)⟩, ⟨128, true, (11157/25000)⟩, ⟨237, true, (287733/1000000)⟩, ⟨69, true, (344959/1000000)⟩, ⟨45, true, (42839/125000)⟩, ⟨37, true, (320361/1000000)⟩, ⟨13, true, (178347/500000)⟩, ⟨37, false, (101153/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨169, true, (314851/1000000)⟩, ⟨128, true, (11157/25000)⟩, ⟨237, true, (287733/1000000)⟩, ⟨69, true, (344959/1000000)⟩, ⟨45, true, (42839/125000)⟩, ⟨37, true, (320361/1000000)⟩, ⟨13, true, (178347/500000)⟩, ⟨37, false, (101153/200000)⟩, ⟨34, true, (220931/500000)⟩, ⟨25, true, (312739/1000000)⟩, ⟨35, true, (726749/1000000)⟩, ⟨567, true, (126899/1000000)⟩, ⟨67, true, (134361/1000000)⟩, ⟨56, true, (47293/125000)⟩, ⟨457, true, (19589/125000)⟩, ⟨369, false, (88881/250000)⟩, ⟨248, true, (351821/1000000)⟩, ⟨235, true, (422629/1000000)⟩, ⟨357, false, (110987/250000)⟩, ⟨256, true, (141191/1000000)⟩, ⟨89, true, (258/625)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 22, 25, 26, 28, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [10, 53, 6, 22, 31], ⟨15, true, (65769/500000)⟩⟩, ⟨.polynomial 2, [6, 23, 58, 56, 34], ⟨79, true, (1839/15625)⟩⟩, ⟨.polynomial 5, [52, 49, 51, 3, 28], ⟨126, true, (162793/1000000)⟩⟩, ⟨.polynomial 6, [13, 47, 61, 49, 37], ⟨358, true, (67363/500000)⟩⟩, ⟨.polynomial 7, [12, 46, 63, 49, 36], ⟨346, true, (143957/1000000)⟩⟩, ⟨.polynomial 9, [15, 47, 64, 48, 37], ⟨356, true, (9423/50000)⟩⟩, ⟨.polynomial 10, [12, 2, 64, 49, 39], ⟨138, true, (60271/250000)⟩⟩, ⟨.polynomial 56, [16, 53, 11, 24, 40], ⟨245, true, (110731/500000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (110731/500000)⟩, ⟨138, true, (60271/250000)⟩, ⟨356, true, (9423/50000)⟩, ⟨346, true, (143957/1000000)⟩, ⟨358, true, (67363/500000)⟩, ⟨126, true, (162793/1000000)⟩, ⟨79, true, (1839/15625)⟩, ⟨15, true, (65769/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 63, [21, 55, 60, 27, 29], ⟨26, true, (93991/1000000)⟩⟩, ⟨.polynomial 65, [68, 9, 12, 51, 24], ⟨16, true, (43149/250000)⟩⟩, ⟨.polynomial 13, [15, 58, 65, 12, 28], ⟨27, true, (25477/200000)⟩⟩, ⟨.polynomial 58, [3, 63, 51, 2, 27, 24, 36], ⟨46, true, (103159/500000)⟩⟩, ⟨.polynomial 19, [58, 3, 16, 63, 22, 61, 46], ⟨256, true, (141407/1000000)⟩⟩, ⟨.polynomial 20, [62, 6, 60, 58, 29, 55, 40], ⟨468, true, (165943/1000000)⟩⟩, ⟨.polynomial 24, [72, 14, 38, 4, 34, 56, 45], ⟨168, true, (191037/1000000)⟩⟩, ⟨.polynomial 30, [4, 70, 63], ⟨25, true, (62677/200000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (62677/200000)⟩, ⟨168, true, (191037/1000000)⟩, ⟨468, true, (165943/1000000)⟩, ⟨256, true, (141407/1000000)⟩, ⟨46, true, (103159/500000)⟩, ⟨27, true, (25477/200000)⟩, ⟨16, true, (43149/250000)⟩, ⟨26, true, (93991/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [75, 4, 11], ⟨34, true, (17731/40000)⟩⟩, ⟨.polynomial 31, [50, 76, 11], ⟨56, false, (575107/1000000)⟩⟩, ⟨.polynomial 60, [51, 23, 73], ⟨357, false, (221603/500000)⟩⟩, ⟨.polynomial 32, [78, 9, 61], ⟨13, true, (89649/250000)⟩⟩, ⟨.polynomial 52, [71, 7, 14], ⟨235, true, (422867/1000000)⟩⟩, ⟨.polynomial 34, [70, 68, 7], ⟨248, true, (351943/1000000)⟩⟩, ⟨.polynomial 35, [19, 69, 7], ⟨128, true, (44683/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [56, 17, 36, 82, 3, 22], ⟨16, true, (2698/15625)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (2698/15625)⟩, ⟨128, true, (44683/100000)⟩, ⟨248, true, (351943/1000000)⟩, ⟨235, true, (422867/1000000)⟩, ⟨13, true, (89649/250000)⟩, ⟨357, false, (221603/500000)⟩, ⟨56, false, (575107/1000000)⟩, ⟨34, true, (17731/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [57, 18, 37, 83, 55, 47], ⟨369, false, (353307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 67, 1, 84, 8, 70], ⟨346, true, (144163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [33, 67, 38, 85, 30, 72, 40], ⟨456, true, (91259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [57, 65, 81, 83, 18, 76, 24], ⟨267, true, (4073/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 39, 40, 83, 81, 65, 28], ⟨179, true, (1031/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [58, 64, 27, 41, 39, 23, 52], ⟨357, true, (128921/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [59, 65, 28, 42, 34, 3, 69], ⟨457, true, (31393/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 5, 80, 82, 15, 41, 35], ⟨56, true, (23691/62500)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (23691/62500)⟩, ⟨457, true, (31393/200000)⟩, ⟨357, true, (128921/500000)⟩, ⟨179, true, (1031/8000)⟩, ⟨267, true, (4073/40000)⟩, ⟨456, true, (91259/500000)⟩, ⟨346, true, (144163/1000000)⟩, ⟨369, false, (353307/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨56, true, (23691/62500)⟩, ⟨457, true, (31393/200000)⟩, ⟨357, true, (128921/500000)⟩, ⟨179, true, (1031/8000)⟩, ⟨267, true, (4073/40000)⟩, ⟨346, true, (144163/1000000)⟩, ⟨369, false, (353307/1000000)⟩, ⟨16, true, (2698/15625)⟩, ⟨128, true, (44683/100000)⟩, ⟨248, true, (351943/1000000)⟩, ⟨235, true, (422867/1000000)⟩, ⟨357, false, (221603/500000)⟩, ⟨25, true, (62677/200000)⟩, ⟨168, true, (191037/1000000)⟩, ⟨468, true, (165943/1000000)⟩, ⟨256, true, (141407/1000000)⟩, ⟨46, true, (103159/500000)⟩, ⟨27, true, (25477/200000)⟩, ⟨79, true, (1839/15625)⟩, ⟨37, true, (320361/1000000)⟩, ⟨89, true, (258/625)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 30, 37, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 5, 49, 51, 17, 19, 56], ⟨67, true, (26927/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 6, 50, 52, 49, 3, 2], ⟨567, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [28, 16, 49, 51, 52, 10], ⟨126, true, (162883/1000000)⟩⟩, ⟨.polynomial 0, [44, 1], ⟨35, true, (90849/125000)⟩⟩, ⟨.polynomial 61, [63, 20, 9], ⟨34, true, (443481/1000000)⟩⟩, ⟨.polynomial 1, [38, 60, 7], ⟨37, false, (20229/40000)⟩⟩, ⟨.polynomial 40, [65, 13, 48], ⟨13, true, (22417/62500)⟩⟩, ⟨.polynomial 41, [66, 6, 48], ⟨37, true, (64127/200000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (64127/200000)⟩, ⟨13, true, (22417/62500)⟩, ⟨37, false, (20229/40000)⟩, ⟨34, true, (443481/1000000)⟩, ⟨35, true, (90849/125000)⟩, ⟨126, true, (162883/1000000)⟩, ⟨567, true, (63471/500000)⟩, ⟨67, true, (26927/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [64, 63, 9], ⟨45, true, (68593/200000)⟩⟩, ⟨.polynomial 64, [8, 27, 44], ⟨69, true, (345331/1000000)⟩⟩, ⟨.polynomial 62, [61, 14, 51], ⟨237, true, (11513/40000)⟩⟩, ⟨.polynomial 44, [8, 58, 24], ⟨128, true, (11173/25000)⟩⟩, ⟨.polynomial 46, [48, 15, 47], ⟨169, true, (2519/8000)⟩⟩, ⟨.polynomial 2, [5, 35, 70, 68, 46], ⟨79, true, (117733/1000000)⟩⟩, ⟨.polynomial 5, [64, 61, 63, 2, 40], ⟨126, true, (162897/1000000)⟩⟩, ⟨.polynomial 6, [11, 59, 73, 61, 49], ⟨358, true, (134731/1000000)⟩⟩]
def state31 : List Endpoint := [⟨358, true, (134731/1000000)⟩, ⟨126, true, (162897/1000000)⟩, ⟨79, true, (117733/1000000)⟩, ⟨169, true, (2519/8000)⟩, ⟨128, true, (11173/25000)⟩, ⟨237, true, (11513/40000)⟩, ⟨69, true, (345331/1000000)⟩, ⟨45, true, (68593/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 7, [11, 58, 75, 61, 48], ⟨346, true, (144193/1000000)⟩⟩, ⟨.polynomial 9, [13, 59, 76, 60, 49], ⟨356, true, (188467/1000000)⟩⟩, ⟨.polynomial 10, [11, 2, 76, 61, 51], ⟨138, true, (241397/1000000)⟩⟩, ⟨.polynomial 56, [31, 65, 10, 29, 52], ⟨245, true, (22179/100000)⟩⟩, ⟨.polynomial 63, [20, 67, 72, 35, 41], ⟨26, true, (94159/1000000)⟩⟩, ⟨.polynomial 65, [80, 8, 11, 63, 27], ⟨16, true, (21723/125000)⟩⟩, ⟨.polynomial 13, [14, 70, 77, 11, 33], ⟨27, true, (31919/250000)⟩⟩, ⟨.polynomial 58, [3, 75, 63, 2, 32, 23, 48], ⟨46, true, (206753/1000000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (206753/1000000)⟩, ⟨27, true, (31919/250000)⟩, ⟨16, true, (21723/125000)⟩, ⟨26, true, (94159/1000000)⟩, ⟨245, true, (22179/100000)⟩, ⟨138, true, (241397/1000000)⟩, ⟨356, true, (188467/1000000)⟩, ⟨346, true, (144193/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [70, 3, 15, 75, 20, 73, 58], ⟨256, true, (141471/1000000)⟩⟩, ⟨.polynomial 20, [74, 6, 72, 70, 34, 67, 52], ⟨468, true, (83003/500000)⟩⟩, ⟨.polynomial 24, [84, 13, 50, 4, 46, 68, 57], ⟨168, true, (95651/500000)⟩⟩, ⟨.polynomial 30, [4, 82, 75], ⟨25, true, (78419/250000)⟩⟩, ⟨.polynomial 59, [87, 4, 11], ⟨34, true, (221973/500000)⟩⟩, ⟨.polynomial 31, [62, 88, 11], ⟨56, false, (5751/10000)⟩⟩, ⟨.polynomial 60, [63, 22, 85], ⟨357, false, (110733/250000)⟩⟩, ⟨.polynomial 32, [90, 9, 73], ⟨13, true, (44973/125000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (44973/125000)⟩, ⟨357, false, (110733/250000)⟩, ⟨56, false, (5751/10000)⟩, ⟨34, true, (221973/500000)⟩, ⟨25, true, (78419/250000)⟩, ⟨168, true, (95651/500000)⟩, ⟨468, true, (83003/500000)⟩, ⟨256, true, (141471/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [83, 7, 14], ⟨235, true, (211469/500000)⟩⟩, ⟨.polynomial 34, [82, 80, 7], ⟨248, true, (176003/500000)⟩⟩, ⟨.polynomial 35, [19, 81, 7], ⟨128, true, (447199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [68, 17, 35, 94, 66, 58], ⟨369, false, (2821/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 78, 14, 95, 7, 81], ⟨346, true, (7213/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [31, 78, 36, 96, 28, 83, 38], ⟨456, true, (91307/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 76, 92, 94, 17, 87, 23], ⟨267, true, (101859/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 37, 38, 94, 92, 76, 26], ⟨179, true, (128879/1000000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (128879/1000000)⟩, ⟨267, true, (101859/1000000)⟩, ⟨456, true, (91307/500000)⟩, ⟨346, true, (7213/50000)⟩, ⟨369, false, (2821/8000)⟩, ⟨128, true, (447199/1000000)⟩, ⟨248, true, (176003/500000)⟩, ⟨235, true, (211469/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨179, true, (128879/1000000)⟩, ⟨267, true, (101859/1000000)⟩, ⟨456, true, (91307/500000)⟩, ⟨346, true, (7213/50000)⟩, ⟨369, false, (2821/8000)⟩, ⟨128, true, (447199/1000000)⟩, ⟨248, true, (176003/500000)⟩, ⟨235, true, (211469/500000)⟩, ⟨13, true, (44973/125000)⟩, ⟨357, false, (110733/250000)⟩, ⟨25, true, (78419/250000)⟩, ⟨168, true, (95651/500000)⟩, ⟨468, true, (83003/500000)⟩, ⟨256, true, (141471/1000000)⟩, ⟨46, true, (206753/1000000)⟩, ⟨27, true, (31919/250000)⟩, ⟨356, true, (188467/1000000)⟩, ⟨79, true, (117733/1000000)⟩, ⟨45, true, (68593/200000)⟩, ⟨37, true, (64127/200000)⟩, ⟨35, true, (90849/125000)⟩, ⟨67, true, (26927/200000)⟩, ⟨89, true, (258/625)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨389, true, (177187/1000000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 22, 26, 31, 32, 36, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [31, 37, 17, 21, 20, 16, 25], ⟨357, true, (128927/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 38, 18, 22, 19, 3, 42], ⟨457, true, (157037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [32, 5, 53, 55, 12, 22, 20], ⟨56, true, (75861/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 6, 54, 56, 18, 22, 61], ⟨67, true, (33687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [34, 7, 55, 57, 54, 3, 2], ⟨567, true, (25391/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [33, 17, 54, 56, 57, 10], ⟨126, true, (162943/1000000)⟩⟩, ⟨.polynomial 0, [49, 1], ⟨35, true, (145361/200000)⟩⟩, ⟨.polynomial 61, [68, 21, 10], ⟨34, true, (444013/1000000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (444013/1000000)⟩, ⟨35, true, (145361/200000)⟩, ⟨126, true, (162943/1000000)⟩, ⟨567, true, (25391/200000)⟩, ⟨67, true, (33687/250000)⟩, ⟨56, true, (75861/200000)⟩, ⟨457, true, (157037/1000000)⟩, ⟨357, true, (128927/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [43, 65, 7], ⟨37, false, (505713/1000000)⟩⟩, ⟨.polynomial 41, [70, 5, 52], ⟨37, true, (80187/250000)⟩⟩, ⟨.polynomial 42, [68, 67, 8], ⟨45, true, (343037/1000000)⟩⟩, ⟨.polynomial 64, [7, 28, 48], ⟨69, true, (345481/1000000)⟩⟩, ⟨.polynomial 62, [65, 13, 55], ⟨237, true, (287859/1000000)⟩⟩, ⟨.polynomial 44, [7, 62, 24], ⟨128, true, (89449/200000)⟩⟩, ⟨.polynomial 46, [52, 14, 51], ⟨169, true, (314879/1000000)⟩⟩, ⟨.polynomial 2, [5, 39, 74, 72, 50], ⟨79, true, (117747/1000000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (117747/1000000)⟩, ⟨169, true, (314879/1000000)⟩, ⟨128, true, (89449/200000)⟩, ⟨237, true, (287859/1000000)⟩, ⟨69, true, (345481/1000000)⟩, ⟨45, true, (343037/1000000)⟩, ⟨37, true, (80187/250000)⟩, ⟨37, false, (505713/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 5, [68, 65, 67, 2, 44], ⟨126, true, (162951/1000000)⟩⟩, ⟨.polynomial 6, [10, 63, 77, 65, 53], ⟨358, true, (134733/1000000)⟩⟩, ⟨.polynomial 7, [10, 62, 79, 65, 52], ⟨346, true, (14427/100000)⟩⟩, ⟨.polynomial 9, [12, 63, 80, 64, 53], ⟨356, true, (188469/1000000)⟩⟩, ⟨.polynomial 10, [28, 2, 80, 65, 55], ⟨138, true, (241573/1000000)⟩⟩, ⟨.polynomial 56, [31, 69, 10, 28, 56], ⟨245, true, (221903/1000000)⟩⟩, ⟨.polynomial 63, [19, 71, 76, 35, 45], ⟨26, true, (11777/125000)⟩⟩, ⟨.polynomial 65, [84, 8, 11, 67, 27], ⟨16, true, (2177/12500)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (2177/12500)⟩, ⟨26, true, (11777/125000)⟩, ⟨245, true, (221903/1000000)⟩, ⟨138, true, (241573/1000000)⟩, ⟨356, true, (188469/1000000)⟩, ⟨346, true, (14427/100000)⟩, ⟨358, true, (134733/1000000)⟩, ⟨126, true, (162951/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 13, [14, 74, 81, 11, 33], ⟨27, true, (25557/200000)⟩⟩, ⟨.polynomial 58, [3, 79, 67, 2, 31, 22, 52], ⟨46, true, (41383/200000)⟩⟩, ⟨.polynomial 19, [74, 3, 15, 79, 19, 77, 62], ⟨256, true, (141491/1000000)⟩⟩, ⟨.polynomial 20, [78, 6, 76, 74, 33, 71, 56], ⟨468, true, (166041/1000000)⟩⟩, ⟨.polynomial 24, [88, 13, 54, 4, 50, 72, 61], ⟨168, true, (23923/125000)⟩⟩, ⟨.polynomial 30, [4, 86, 79], ⟨25, true, (62757/200000)⟩⟩, ⟨.polynomial 59, [91, 4, 11], ⟨34, true, (88837/200000)⟩⟩, ⟨.polynomial 31, [66, 92, 11], ⟨56, false, (287549/500000)⟩⟩]
def state38 : List Endpoint := [⟨56, false, (287549/500000)⟩, ⟨34, true, (88837/200000)⟩, ⟨25, true, (62757/200000)⟩, ⟨168, true, (23923/125000)⟩, ⟨468, true, (166041/1000000)⟩, ⟨256, true, (141491/1000000)⟩, ⟨46, true, (41383/200000)⟩, ⟨27, true, (25557/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨56, false, (287549/500000)⟩, ⟨34, true, (88837/200000)⟩, ⟨25, true, (62757/200000)⟩, ⟨168, true, (23923/125000)⟩, ⟨468, true, (166041/1000000)⟩, ⟨256, true, (141491/1000000)⟩, ⟨46, true, (41383/200000)⟩, ⟨27, true, (25557/200000)⟩, ⟨16, true, (2177/12500)⟩, ⟨26, true, (11777/125000)⟩, ⟨356, true, (188469/1000000)⟩, ⟨358, true, (134733/1000000)⟩, ⟨126, true, (162951/1000000)⟩, ⟨79, true, (117747/1000000)⟩, ⟨169, true, (314879/1000000)⟩, ⟨45, true, (343037/1000000)⟩, ⟨37, true, (80187/250000)⟩, ⟨37, false, (505713/1000000)⟩, ⟨35, true, (145361/200000)⟩, ⟨567, true, (25391/200000)⟩, ⟨67, true, (33687/250000)⟩, ⟨56, true, (75861/200000)⟩, ⟨457, true, (157037/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨248, false, (567484642123/1000000000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (547081/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 21, 22, 23, 25, 27, 28, 29, 30, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [34, 16, 56], ⟨357, false, (442819/1000000)⟩⟩, ⟨.polynomial 32, [61, 9, 44], ⟨13, true, (2251/6250)⟩⟩, ⟨.polynomial 52, [54, 7, 12], ⟨235, true, (5287/12500)⟩⟩, ⟨.polynomial 34, [53, 51, 7], ⟨248, true, (352041/1000000)⟩⟩, ⟨.polynomial 35, [16, 52, 7], ⟨128, true, (89467/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [39, 15, 26, 65, 37, 30], ⟨369, false, (176193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [39, 49, 14, 66, 7, 52], ⟨346, true, (28859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [24, 49, 27, 67, 22, 54, 29], ⟨456, true, (182641/1000000)⟩⟩]
def state39 : List Endpoint := [⟨456, true, (182641/1000000)⟩, ⟨346, true, (28859/200000)⟩, ⟨369, false, (176193/500000)⟩, ⟨128, true, (89467/200000)⟩, ⟨248, true, (352041/1000000)⟩, ⟨235, true, (5287/12500)⟩, ⟨13, true, (2251/6250)⟩, ⟨357, false, (442819/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [39, 47, 63, 65, 17, 58, 20], ⟨267, true, (101873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 28, 29, 65, 63, 47, 23], ⟨179, true, (1611/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 46, 23, 30, 28, 20, 35], ⟨357, true, (128929/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 47, 24, 31, 26, 3, 51], ⟨457, true, (78529/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 5, 62, 64, 14, 30, 27], ⟨56, true, (189697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 6, 63, 65, 20, 29, 70], ⟨67, true, (16849/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 7, 64, 66, 63, 3, 2], ⟨567, true, (126959/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [42, 19, 63, 65, 66, 10], ⟨126, true, (32593/200000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (32593/200000)⟩, ⟨567, true, (126959/1000000)⟩, ⟨67, true, (16849/125000)⟩, ⟨56, true, (189697/500000)⟩, ⟨457, true, (78529/500000)⟩, ⟨357, true, (128929/500000)⟩, ⟨179, true, (1611/12500)⟩, ⟨267, true, (101873/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [58, 1], ⟨35, true, (726809/1000000)⟩⟩, ⟨.polynomial 61, [77, 23, 10], ⟨34, true, (44421/100000)⟩⟩, ⟨.polynomial 1, [52, 74, 7], ⟨37, false, (505709/1000000)⟩⟩, ⟨.polynomial 41, [79, 5, 61], ⟨37, true, (40099/125000)⟩⟩, ⟨.polynomial 42, [77, 76, 8], ⟨45, true, (171529/500000)⟩⟩, ⟨.polynomial 64, [7, 34, 57], ⟨69, true, (345539/1000000)⟩⟩, ⟨.polynomial 62, [74, 13, 64], ⟨237, true, (287873/1000000)⟩⟩, ⟨.polynomial 44, [7, 71, 26], ⟨128, true, (447349/1000000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (447349/1000000)⟩, ⟨237, true, (287873/1000000)⟩, ⟨69, true, (345539/1000000)⟩, ⟨45, true, (171529/500000)⟩, ⟨37, true, (40099/125000)⟩, ⟨37, false, (505709/1000000)⟩, ⟨34, true, (44421/100000)⟩, ⟨35, true, (726809/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [61, 14, 60], ⟨169, true, (984/3125)⟩⟩, ⟨.polynomial 2, [5, 49, 83, 81, 59], ⟨79, true, (117753/1000000)⟩⟩, ⟨.polynomial 5, [77, 74, 76, 2, 53], ⟨126, true, (20371/125000)⟩⟩, ⟨.polynomial 7, [9, 70, 87, 73, 60], ⟨346, true, (144299/1000000)⟩⟩, ⟨.polynomial 10, [26, 39, 87, 72, 62], ⟨138, true, (7551/31250)⟩⟩, ⟨.polynomial 56, [31, 76, 8, 26, 63], ⟨245, true, (11097/50000)⟩⟩, ⟨.polynomial 63, [17, 78, 83, 35, 53], ⟨26, true, (23559/250000)⟩⟩, ⟨.polynomial 65, [91, 6, 9, 74, 25], ⟨16, true, (87147/500000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (87147/500000)⟩, ⟨26, true, (23559/250000)⟩, ⟨245, true, (11097/50000)⟩, ⟨138, true, (7551/31250)⟩, ⟨346, true, (144299/1000000)⟩, ⟨126, true, (20371/125000)⟩, ⟨79, true, (117753/1000000)⟩, ⟨169, true, (984/3125)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨16, true, (87147/500000)⟩, ⟨26, true, (23559/250000)⟩, ⟨245, true, (11097/50000)⟩, ⟨138, true, (7551/31250)⟩, ⟨346, true, (144299/1000000)⟩, ⟨126, true, (20371/125000)⟩, ⟨79, true, (117753/1000000)⟩, ⟨169, true, (984/3125)⟩, ⟨237, true, (287873/1000000)⟩, ⟨45, true, (171529/500000)⟩, ⟨37, true, (40099/125000)⟩, ⟨37, false, (505709/1000000)⟩, ⟨35, true, (726809/1000000)⟩, ⟨67, true, (16849/125000)⟩, ⟨56, true, (189697/500000)⟩, ⟨457, true, (78529/500000)⟩, ⟨248, true, (352041/1000000)⟩, ⟨357, false, (442819/1000000)⟩, ⟨356, true, (188469/1000000)⟩, ⟨358, true, (134733/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨69, false, (527772857571/1000000000000)⟩, ⟨14, false, (372931/500000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 18, 19, 20, 28, 31, 42, 43, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 13, [10, 44, 50, 8, 17], ⟨27, true, (12783/100000)⟩⟩, ⟨.polynomial 58, [3, 48, 37, 2, 17, 15, 24], ⟨46, true, (103489/500000)⟩⟩, ⟨.polynomial 19, [44, 3, 11, 48, 14, 47, 33], ⟨256, true, (70749/500000)⟩⟩, ⟨.polynomial 20, [48, 6, 46, 44, 19, 41, 27], ⟨468, true, (33211/200000)⟩⟩, ⟨.polynomial 30, [3, 54, 48], ⟨25, true, (31383/100000)⟩⟩, ⟨.polynomial 59, [59, 3, 9], ⟨34, true, (444277/1000000)⟩⟩, ⟨.polynomial 60, [36, 16, 56], ⟨357, false, (17711/40000)⟩⟩, ⟨.polynomial 32, [61, 7, 45], ⟨13, true, (180147/500000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (180147/500000)⟩, ⟨357, false, (17711/40000)⟩, ⟨34, true, (444277/1000000)⟩, ⟨25, true, (31383/100000)⟩, ⟨468, true, (33211/200000)⟩, ⟨256, true, (70749/500000)⟩, ⟨46, true, (103489/500000)⟩, ⟨27, true, (12783/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 52, [54, 5, 26], ⟨235, true, (422967/1000000)⟩⟩, ⟨.polynomial 34, [54, 52, 5], ⟨248, true, (70411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [40, 28, 24, 64, 38, 32], ⟨369, false, (352301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [40, 49, 11, 65, 5, 52], ⟨346, true, (144309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [23, 49, 25, 66, 21, 54, 27], ⟨456, true, (182649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [40, 47, 62, 64, 14, 58, 18], ⟨267, true, (50939/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 46, 20, 27, 26, 32, 36], ⟨357, true, (12893/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 47, 21, 28, 24, 2, 50], ⟨457, true, (31413/200000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (31413/200000)⟩, ⟨357, true, (12893/50000)⟩, ⟨267, true, (50939/500000)⟩, ⟨456, true, (182649/1000000)⟩, ⟨346, true, (144309/1000000)⟩, ⟨369, false, (352301/1000000)⟩, ⟨248, true, (70411/200000)⟩, ⟨235, true, (422967/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 4, 61, 62, 11, 28, 25], ⟨56, true, (37943/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 5, 62, 63, 16, 27, 68], ⟨67, true, (134809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 6, 63, 64, 62, 3, 2], ⟨567, true, (1587/12500)⟩⟩, ⟨.polynomial 0, [56, 0], ⟨35, true, (72681/100000)⟩⟩, ⟨.polynomial 61, [74, 18, 8], ⟨34, true, (444287/1000000)⟩⟩, ⟨.polynomial 41, [75, 3, 58], ⟨37, true, (320809/1000000)⟩⟩, ⟨.polynomial 42, [73, 72, 6], ⟨45, true, (68613/200000)⟩⟩, ⟨.polynomial 64, [5, 29, 55], ⟨69, true, (172781/500000)⟩⟩]
def state45 : List Endpoint := [⟨69, true, (172781/500000)⟩, ⟨45, true, (68613/200000)⟩, ⟨37, true, (320809/1000000)⟩, ⟨34, true, (444287/1000000)⟩, ⟨35, true, (72681/100000)⟩, ⟨567, true, (1587/12500)⟩, ⟨67, true, (134809/1000000)⟩, ⟨56, true, (37943/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨69, true, (172781/500000)⟩, ⟨45, true, (68613/200000)⟩, ⟨37, true, (320809/1000000)⟩, ⟨34, true, (444287/1000000)⟩, ⟨35, true, (72681/100000)⟩, ⟨56, true, (37943/100000)⟩, ⟨267, true, (50939/500000)⟩, ⟨369, false, (352301/1000000)⟩, ⟨248, true, (70411/200000)⟩, ⟨235, true, (422967/1000000)⟩, ⟨13, true, (180147/500000)⟩, ⟨357, false, (17711/40000)⟩, ⟨25, true, (31383/100000)⟩, ⟨256, true, (70749/500000)⟩, ⟨169, true, (984/3125)⟩, ⟨356, true, (188469/1000000)⟩, ⟨358, true, (134733/1000000)⟩, ⟨568, false, (128513/250000)⟩, ⟨59, true, (56613/500000)⟩, ⟨359, true, (29213/200000)⟩, ⟨258, false, (49209903703/62500000000)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨234, false, (156726920557/250000000000)⟩, ⟨39, false, (9029487433247/11000000000000)⟩, ⟨13, false, (319440387877/500000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨34, false, (399347756879/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (567918044799/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨345, true, (143433/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 7, 10, 13, 14, 15, 16, 17, 19, 21, 31, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 62, [39, 6, 30], ⟨237, true, (143939/500000)⟩⟩, ⟨.polynomial 2, [3, 19, 45, 43, 26], ⟨79, true, (29439/250000)⟩⟩, ⟨.polynomial 7, [5, 33, 48, 36, 26], ⟨346, true, (14431/100000)⟩⟩, ⟨.polynomial 10, [13, 19, 48, 35, 28], ⟨138, true, (241653/1000000)⟩⟩, ⟨.polynomial 56, [16, 39, 5, 13, 29], ⟨245, true, (110977/500000)⟩⟩, ⟨.polynomial 63, [10, 41, 45, 18, 22], ⟨26, true, (94243/1000000)⟩⟩, ⟨.polynomial 65, [52, 20, 6, 37, 13], ⟨16, true, (87171/500000)⟩⟩, ⟨.polynomial 13, [9, 44, 49, 6, 18], ⟨27, true, (127847/1000000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (127847/1000000)⟩, ⟨16, true, (87171/500000)⟩, ⟨26, true, (94243/1000000)⟩, ⟨245, true, (110977/500000)⟩, ⟨138, true, (241653/1000000)⟩, ⟨346, true, (14431/100000)⟩, ⟨79, true, (29439/250000)⟩, ⟨237, true, (143939/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [3, 48, 37, 2, 16, 13, 28], ⟨46, true, (51751/250000)⟩⟩, ⟨.polynomial 19, [44, 3, 10, 48, 13, 47, 35], ⟨256, true, (283/2000)⟩⟩, ⟨.polynomial 20, [48, 6, 46, 44, 18, 41, 31], ⟨468, true, (8303/50000)⟩⟩, ⟨.polynomial 30, [3, 53, 48], ⟨25, true, (313847/1000000)⟩⟩, ⟨.polynomial 59, [58, 3, 9], ⟨34, true, (222157/500000)⟩⟩, ⟨.polynomial 32, [59, 6, 44], ⟨13, true, (180171/500000)⟩⟩, ⟨.polynomial 34, [52, 50, 3], ⟨248, true, (17603/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [40, 30, 20, 61, 38, 34], ⟨369, false, (352267/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, false, (352267/1000000)⟩, ⟨248, true, (17603/50000)⟩, ⟨13, true, (180171/500000)⟩, ⟨34, true, (222157/500000)⟩, ⟨25, true, (313847/1000000)⟩, ⟨468, true, (8303/50000)⟩, ⟨256, true, (283/2000)⟩, ⟨46, true, (51751/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [40, 47, 9, 62, 3, 50], ⟨346, true, (72157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [39, 0, 55, 56, 5, 21, 18], ⟨56, true, (379443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 1, 56, 57, 10, 20, 61], ⟨67, true, (4213/31250)⟩⟩, ⟨.polynomial 53, [44, 65, 1], ⟨356, false, (96031/250000)⟩⟩, ⟨.polynomial 41, [66, 1, 50], ⟨37, true, (20051/62500)⟩⟩, ⟨.polynomial 64, [2, 19, 48], ⟨69, true, (86393/250000)⟩⟩, ⟨.polynomial 10, [8, 38, 67, 54, 47], ⟨138, true, (241661/1000000)⟩⟩, ⟨.polynomial 63, [5, 59, 63, 13, 40], ⟨26, true, (47123/500000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (47123/500000)⟩, ⟨138, true, (241661/1000000)⟩, ⟨69, true, (86393/250000)⟩, ⟨37, true, (20051/62500)⟩, ⟨356, false, (96031/250000)⟩, ⟨67, true, (4213/31250)⟩, ⟨56, true, (379443/1000000)⟩, ⟨346, true, (72157/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨26, true, (47123/500000)⟩, ⟨138, true, (241661/1000000)⟩, ⟨69, true, (86393/250000)⟩, ⟨37, true, (20051/62500)⟩, ⟨356, false, (96031/250000)⟩, ⟨369, false, (352267/1000000)⟩, ⟨248, true, (17603/50000)⟩, ⟨79, true, (29439/250000)⟩, ⟨169, true, (984/3125)⟩, ⟨123, false, (159721058001/250000000000)⟩, ⟨35, false, (856567/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (547081/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 8, 9, 22, 38, 45, 49, 51, 52, 55, 57, 58, 60, 62, 64, 65, 66, 68, 69, 70, 71] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 65, [23, 8, 2, 13, 5], ⟨16, true, (87181/500000)⟩⟩, ⟨.polynomial 20, [18, 2, 17, 16, 7, 14, 10], ⟨468, true, (83031/500000)⟩⟩, ⟨.polynomial 66, [2, 20, 18], ⟨28, true, (140123/500000)⟩⟩, ⟨.polynomial 60, [13, 6, 23], ⟨357, false, (442751/1000000)⟩⟩, ⟨.polynomial 32, [27, 3, 17], ⟨13, true, (180181/500000)⟩⟩, ⟨.polynomial 34, [22, 21, 3], ⟨248, true, (176031/500000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (176031/500000)⟩, ⟨13, true, (180181/500000)⟩, ⟨357, false, (442751/1000000)⟩, ⟨28, true, (140123/500000)⟩, ⟨468, true, (83031/500000)⟩, ⟨16, true, (87181/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-180181/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-176031/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-20051/62500),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-29439/250000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation16
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (137100681/100000000)
end CoordinateRelation16
def factor16 : Polynomial := [((96031/250000),[4, 13]), ((98688281/100000000),[2, 13]), ((-96031/250000),[12]), ((-98688281/100000000),[2]), ((-137100681/100000000),[6, 13]), ((137100681/100000000),[6]), ((137100681/100000000),[7, 12]), ((-137100681/100000000),[4, 7])]
def factor17 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-140123/500000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-984/3125),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((442751/1000000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (180181/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((180181/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (176031/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((176031/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨37, true, (20051/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((20051/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (29439/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((29439/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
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
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (5611/10000) (3049/10000) (137100681/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (5611/10000) (984/3125) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (984/3125)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (96031/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((96031/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor16
    norm_num [CoordinateRelation16.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨28, true, (140123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((140123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨169, true, (984/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((984/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (442751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((442751/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((172327/1000000),(88807/200000)), ((33651/250000),(184421/500000)), ((143731/200000),(427977/500000)), ((61751/100000),(427977/500000)), ((61751/100000),(427977/500000)), ((61751/100000),(431619/500000)), ((403737/1000000),(594699/1000000)), ((159131/1000000),(280177/1000000)), ((201489/1000000),(478019/1000000)), ((450893/1000000),(5803/8000)), ((1793/2000),1), ((210831/1000000),(17991/40000)), ((175943/1000000),(31657/55000)), ((54177/62500),1)]

def box0 : Box := [((127069/1000000),(452227/1000000)), ((124683/1000000),(79211/200000)), ((177807/250000),(428269/500000)), ((152631/250000),(856567/1000000)), ((547057/1000000),(856567/1000000)), ((547773/1000000),(872931/1000000)), ((381977/1000000),(607239/1000000)), ((29111/200000),(45751/125000)), ((5557/31250),(487911/1000000)), ((214357/500000),(770997/1000000)), ((890029/1000000),1), ((104157/500000),(454357/1000000)), ((124683/1000000),(31657/55000)), ((425947/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(104157/500000)⟩, ⟨1,13,true,(425947/500000)⟩, ⟨2,0,false,(452227/1000000)⟩, ⟨2,5,true,(547773/1000000)⟩, ⟨3,3,true,(152631/250000)⟩, ⟨3,11,false,(454357/1000000)⟩, ⟨4,2,false,(428269/500000)⟩, ⟨4,10,true,(890029/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127069/1000000),(452227/1000000)), ((124683/1000000),(24747/62500)), ((177807/250000),(428269/500000)), ((152631/250000),(856567/1000000)), ((547057/1000000),(856567/1000000)), ((547773/1000000),(872931/1000000)), ((382011/1000000),(607179/1000000)), ((145569/1000000),(360521/1000000)), ((5557/31250),(243933/500000)), ((214621/500000),(770731/1000000)), ((890029/1000000),1), ((104157/500000),(454357/1000000)), ((124683/1000000),(31657/55000)), ((425947/500000),1)]
def cutGroup1 : List Cut := [⟨5,6,false,(607179/1000000)⟩, ⟨6,8,false,(243933/500000)⟩, ⟨7,9,false,(770731/1000000)⟩, ⟨8,7,true,(145569/1000000)⟩, ⟨9,7,false,(360521/1000000)⟩, ⟨10,1,false,(24747/62500)⟩, ⟨10,6,true,(382011/1000000)⟩, ⟨11,9,true,(214621/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((41529/250000),(452227/1000000)), ((16447/125000),(24747/62500)), ((177807/250000),(428269/500000)), ((152631/250000),(428269/500000)), ((152631/250000),(428269/500000)), ((152631/250000),(872931/1000000)), ((382011/1000000),(607179/1000000)), ((145569/1000000),(280177/1000000)), ((178057/1000000),(243933/500000)), ((214621/500000),(770731/1000000)), ((890029/1000000),1), ((104157/500000),(454357/1000000)), ((124683/1000000),(31657/55000)), ((425947/500000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(178057/1000000)⟩, ⟨13,5,true,(152631/250000)⟩, ⟨14,4,false,(428269/500000)⟩, ⟨15,3,false,(428269/500000)⟩, ⟨15,4,true,(152631/250000)⟩, ⟨16,7,false,(280177/1000000)⟩, ⟨17,0,true,(41529/250000)⟩, ⟨18,1,true,(16447/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((41529/250000),(113053/250000)), ((16447/125000),(24747/62500)), ((717589/1000000),(428227/500000)), ((614069/1000000),(428269/500000)), ((152631/250000),(428269/500000)), ((152631/250000),(872931/1000000)), ((382011/1000000),(607179/1000000)), ((145569/1000000),(280177/1000000)), ((178057/1000000),(243933/500000)), ((214621/500000),(770731/1000000)), ((890029/1000000),1), ((104333/500000),(90227/200000)), ((16447/125000),(31657/55000)), ((432363/500000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(104333/500000)⟩, ⟨1,2,true,(717589/1000000)⟩, ⟨1,13,true,(432363/500000)⟩, ⟨2,0,false,(113053/250000)⟩, ⟨19,12,true,(16447/125000)⟩, ⟨3,3,true,(614069/1000000)⟩, ⟨3,11,false,(90227/200000)⟩, ⟨4,2,false,(428227/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((41529/250000),(113053/250000)), ((16447/125000),(387071/1000000)), ((717589/1000000),(428227/500000)), ((614069/1000000),(428269/500000)), ((152631/250000),(428269/500000)), ((152631/250000),(435859/500000)), ((382011/1000000),(606749/1000000)), ((155259/1000000),(280177/1000000)), ((178057/1000000),(243779/500000)), ((214621/500000),(368671/500000)), ((178993/200000),1), ((104333/500000),(90227/200000)), ((84307/500000),(31657/55000)), ((432363/500000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(178993/200000)⟩, ⟨20,5,false,(435859/500000)⟩, ⟨21,12,true,(84307/500000)⟩, ⟨5,6,false,(606749/1000000)⟩, ⟨6,8,false,(243779/500000)⟩, ⟨7,9,false,(368671/500000)⟩, ⟨8,7,true,(155259/1000000)⟩, ⟨10,1,false,(387071/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((41529/250000),(113053/250000)), ((16447/125000),(387071/1000000)), ((717589/1000000),(428227/500000)), ((614069/1000000),(428269/500000)), ((152631/250000),(428227/500000)), ((614069/1000000),(172959/200000)), ((198783/500000),(606749/1000000)), ((155303/1000000),(280177/1000000)), ((98917/500000),(243779/500000)), ((55767/125000),(368671/500000)), ((178993/200000),1), ((104333/500000),(90227/200000)), ((84307/500000),(31657/55000)), ((432363/500000),1)]
def cutGroup5 : List Cut := [⟨10,6,true,(198783/500000)⟩, ⟨22,7,true,(155303/1000000)⟩, ⟨11,9,true,(55767/125000)⟩, ⟨23,8,true,(97947/500000)⟩, ⟨12,8,true,(98917/500000)⟩, ⟨13,5,true,(614069/1000000)⟩, ⟨14,4,false,(428227/500000)⟩, ⟨24,5,false,(172959/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((172327/1000000),(113053/250000)), ((67151/500000),(387071/1000000)), ((143731/200000),(428227/500000)), ((614069/1000000),(428227/500000)), ((614069/1000000),(428227/500000)), ((614069/1000000),(172959/200000)), ((198783/500000),(606749/1000000)), ((155303/1000000),(280177/1000000)), ((98917/500000),(243779/500000)), ((55767/125000),(368671/500000)), ((178993/200000),1), ((210831/1000000),(90227/200000)), ((84307/500000),(31657/55000)), ((54177/62500),1)]
def cutGroup6 : List Cut := [⟨25,1,true,(33277/250000)⟩, ⟨15,3,false,(428227/500000)⟩, ⟨15,4,true,(614069/1000000)⟩, ⟨17,0,true,(172327/1000000)⟩, ⟨18,1,true,(67151/500000)⟩, ⟨0,11,true,(210831/1000000)⟩, ⟨1,2,true,(143731/200000)⟩, ⟨1,13,true,(54177/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((172327/1000000),(88807/200000)), ((67151/500000),(387071/1000000)), ((143731/200000),(427977/500000)), ((61751/100000),(428227/500000)), ((614069/1000000),(428227/500000)), ((614069/1000000),(172959/200000)), ((198783/500000),(594699/1000000)), ((155303/1000000),(280177/1000000)), ((98917/500000),(478019/1000000)), ((55767/125000),(368671/500000)), ((1793/2000),1), ((210831/1000000),(17991/40000)), ((175943/1000000),(31657/55000)), ((54177/62500),1)]
def cutGroup7 : List Cut := [⟨2,0,false,(88807/200000)⟩, ⟨3,3,true,(61751/100000)⟩, ⟨3,11,false,(17991/40000)⟩, ⟨4,2,false,(427977/500000)⟩, ⟨4,10,true,(1793/2000)⟩, ⟨21,12,true,(175943/1000000)⟩, ⟨5,6,false,(594699/1000000)⟩, ⟨6,8,false,(478019/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((172327/1000000),(88807/200000)), ((67151/500000),(184421/500000)), ((143731/200000),(427977/500000)), ((61751/100000),(428227/500000)), ((614069/1000000),(428227/500000)), ((61751/100000),(172959/200000)), ((403737/1000000),(594699/1000000)), ((159131/1000000),(280177/1000000)), ((201489/1000000),(478019/1000000)), ((450893/1000000),(5803/8000)), ((1793/2000),1), ((210831/1000000),(17991/40000)), ((175943/1000000),(31657/55000)), ((54177/62500),1)]
def cutGroup8 : List Cut := [⟨7,9,false,(5803/8000)⟩, ⟨8,7,true,(159131/1000000)⟩, ⟨10,1,false,(184421/500000)⟩, ⟨10,6,true,(403737/1000000)⟩, ⟨11,9,true,(450893/1000000)⟩, ⟨23,8,true,(200039/1000000)⟩, ⟨12,8,true,(201489/1000000)⟩, ⟨13,5,true,(61751/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,4,false,(427977/500000)⟩, ⟨24,5,false,(431619/500000)⟩, ⟨25,1,true,(33651/250000)⟩, ⟨15,3,false,(427977/500000)⟩, ⟨15,4,true,(61751/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18879340821/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-199528460483/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-170218397/50000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-48126777859/500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((152216016693/5500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-188812213419/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-19123499467/200000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-267628713/1600000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-337333/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1343213929471/5500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-41254438577/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-172934975733/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6134762569/40000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-60567439879/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-148014012079/1000000000000))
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

def seeds : List Endpoint := [⟨568, false, (490327008447/1000000000000)⟩, ⟨149, false, (38249/100000)⟩, ⟨145, false, (38249/100000)⟩, ⟨139, false, (375551755703/550000000000)⟩, ⟨135, false, (427977/500000)⟩, ⟨134, false, (42900165849/50000000000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨15, false, (295694017047/500000000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37792467013/100000000000)⟩, ⟨156, true, (9068296649/25000000000)⟩, ⟨469, true, (1343213929471/5500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (587491611/6250000000)⟩, ⟨145, true, (3531498571/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (55090325489/200000000000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (201798709641/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨245, true, (13388283447/62500000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (98451997773/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (490327008447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((490327008447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (38249/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((38249/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (38249/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((38249/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (375551755703/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((375551755703/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (427977/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((427977/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (42900165849/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((42900165849/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (201896056587/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((201896056587/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (381792222557/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((381792222557/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (139571715927/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((139571715927/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (6226967313/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((6226967313/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (6174424179/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((6174424179/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5497928514097/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5497928514097/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (10048704937/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((10048704937/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (295694017047/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((295694017047/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (645123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((645123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (690911/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((690911/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (55276804567/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((55276804567/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (4442010666631/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((4442010666631/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (11223704399/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((11223704399/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (295694017047/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((295694017047/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (427977/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((427977/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (398309357863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((398309357863/500000000000))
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
    floor_seed hs (5,1,8) true (37792467013/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-37792467013/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (9068296649/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-9068296649/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (1343213929471/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1343213929471/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (587491611/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-587491611/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (3531498571/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-3531498571/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (63134279249/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-63134279249/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (819489847733/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-819489847733/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (55090325489/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-55090325489/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (61751/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-61751/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (72023/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-72023/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (201798709641/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-201798709641/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (61751/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-61751/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (13388283447/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-13388283447/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (24675472327/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-24675472327/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (98451997773/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-98451997773/200000000000))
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (-1,[569, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [[(-1,[45, 679]), (1,[457, 69]), (-1,[57, 469]), (-1,[47, 569])]]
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
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (0,9,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 9 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,9,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 65, 61], ⟨357, false, (241977/500000)⟩⟩, ⟨.polynomial 1, [63, 62, 35], ⟨45, true, (139999/500000)⟩⟩, ⟨.polynomial 2, [67, 61, 65, 63, 22], ⟨79, true, (105717/1000000)⟩⟩, ⟨.polynomial 3, [75, 53, 73, 55, 9], ⟨24, true, (245463/1000000)⟩⟩, ⟨.polynomial 4, [56, 51, 55, 52, 12], ⟨126, true, (170097/1000000)⟩⟩, ⟨.polynomial 5, [73, 48, 69, 51, 26], ⟨358, true, (131469/1000000)⟩⟩, ⟨.polynomial 6, [75, 46, 72, 51, 25], ⟨346, true, (174519/1000000)⟩⟩, ⟨.polynomial 7, [74, 50, 71, 52, 28], ⟨138, true, (124421/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (124421/500000)⟩, ⟨346, true, (174519/1000000)⟩, ⟨358, true, (131469/1000000)⟩, ⟨126, true, (170097/1000000)⟩, ⟨24, true, (245463/1000000)⟩, ⟨79, true, (105717/1000000)⟩, ⟨45, true, (139999/500000)⟩, ⟨357, false, (241977/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 50, 71, 51, 29], ⟨389, true, (185387/1000000)⟩⟩, ⟨.polynomial 9, [77, 49, 75, 50, 28], ⟨356, true, (208419/1000000)⟩⟩, ⟨.polynomial 10, [76, 48, 73, 50, 29], ⟨369, true, (153011/1000000)⟩⟩, ⟨.polynomial 11, [57, 38, 52, 43, 13], ⟨359, true, (18853/100000)⟩⟩, ⟨.polynomial 12, [77, 61, 73, 66, 11], ⟨27, true, (107229/1000000)⟩⟩, ⟨.polynomial 13, [76, 40, 70, 1, 16], ⟨59, true, (601/5000)⟩⟩, ⟨.polynomial 14, [77, 36, 11, 3, 25], ⟨379, true, (20187/125000)⟩⟩, ⟨.polynomial 15, [47, 39, 45, 42, 16], ⟨569, true, (127217/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (127217/1000000)⟩, ⟨379, true, (20187/125000)⟩, ⟨59, true, (601/5000)⟩, ⟨27, true, (107229/1000000)⟩, ⟨359, true, (18853/100000)⟩, ⟨369, true, (153011/1000000)⟩, ⟨356, true, (208419/1000000)⟩, ⟨389, true, (185387/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 81, 50, 89, 65, 85, 36], ⟨247, true, (1669/12500)⟩⟩, ⟨.polynomial 17, [84, 68, 57, 13, 83, 69, 27], ⟨16, true, (34401/200000)⟩⟩, ⟨.polynomial 18, [84, 1, 55, 14, 83, 69, 28], ⟨67, true, (49553/500000)⟩⟩, ⟨.polynomial 19, [70, 11, 66, 64, 69, 59, 28], ⟨468, true, (85529/500000)⟩⟩, ⟨.polynomial 20, [42, 61, 46, 60, 4, 59, 23], ⟨567, true, (57991/500000)⟩⟩, ⟨.polynomial 21, [3, 47, 45, 82, 78, 0, 32], ⟨157, true, (105499/1000000)⟩⟩, ⟨.polynomial 22, [16, 4, 82, 62, 86, 51, 42], ⟨168, true, (3098/15625)⟩⟩, ⟨.polynomial 23, [64, 45, 50, 60, 11, 48, 26], ⟨567, true, (31083/250000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (31083/250000)⟩, ⟨168, true, (3098/15625)⟩, ⟨157, true, (105499/1000000)⟩, ⟨567, true, (57991/500000)⟩, ⟨468, true, (85529/500000)⟩, ⟨67, true, (49553/500000)⟩, ⟨16, true, (34401/200000)⟩, ⟨247, true, (1669/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [92, 46, 85, 13, 89, 8, 35], ⟨357, true, (228617/1000000)⟩⟩, ⟨.polynomial 25, [23, 47, 86, 55, 87, 9, 36], ⟨457, true, (30303/250000)⟩⟩, ⟨.polynomial 26, [13, 87, 75], ⟨25, true, (293229/1000000)⟩⟩, ⟨.polynomial 27, [47, 93, 17], ⟨56, false, (110907/200000)⟩⟩, ⟨.polynomial 28, [94, 10, 68], ⟨13, true, (71601/200000)⟩⟩, ⟨.polynomial 29, [95, 10, 66], ⟨37, true, (142553/500000)⟩⟩, ⟨.polynomial 30, [92, 91, 4], ⟨45, true, (76803/250000)⟩⟩, ⟨.polynomial 31, [82, 78, 11], ⟨248, true, (178529/500000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (178529/500000)⟩, ⟨45, true, (76803/250000)⟩, ⟨37, true, (142553/500000)⟩, ⟨13, true, (71601/200000)⟩, ⟨56, false, (110907/200000)⟩, ⟨25, true, (293229/1000000)⟩, ⟨457, true, (30303/250000)⟩, ⟨357, true, (228617/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [27, 79, 9], ⟨128, true, (461369/1000000)⟩⟩, ⟨.polynomial 33, [72, 18, 56], ⟨139, true, (43437/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [54, 9, 95, 4, 107, 7], ⟨27, true, (53887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 10, 96, 5, 98, 21], ⟨79, true, (1443/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [55, 76, 18, 102, 99, 2], ⟨369, true, (81891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 77, 19, 103, 6, 83, 72], ⟨456, true, (168167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [57, 78, 20, 104, 51, 42], ⟨156, false, (135949/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 15, 20, 100, 96, 66, 63], ⟨179, true, (124193/1000000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (124193/1000000)⟩, ⟨156, false, (135949/200000)⟩, ⟨456, true, (168167/1000000)⟩, ⟨369, true, (81891/500000)⟩, ⟨79, true, (1443/12500)⟩, ⟨27, true, (53887/500000)⟩, ⟨139, true, (43437/125000)⟩, ⟨128, true, (461369/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (124193/1000000)⟩, ⟨156, false, (135949/200000)⟩, ⟨456, true, (168167/1000000)⟩, ⟨369, true, (81891/500000)⟩, ⟨79, true, (1443/12500)⟩, ⟨27, true, (53887/500000)⟩, ⟨128, true, (461369/1000000)⟩, ⟨248, true, (178529/500000)⟩, ⟨45, true, (76803/250000)⟩, ⟨37, true, (142553/500000)⟩, ⟨13, true, (71601/200000)⟩, ⟨56, false, (110907/200000)⟩, ⟨25, true, (293229/1000000)⟩, ⟨168, true, (3098/15625)⟩, ⟨157, true, (105499/1000000)⟩, ⟨468, true, (85529/500000)⟩, ⟨67, true, (49553/500000)⟩, ⟨59, true, (601/5000)⟩, ⟨359, true, (18853/100000)⟩, ⟨356, true, (208419/1000000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨346, true, (174519/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨134, false, (42900165849/50000000000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37792467013/100000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (55090325489/200000000000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (98451997773/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 26, 28, 30, 31, 33, 40, 42, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 67, 68, 71, 72, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 95, 96, 97, 98, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [30, 40, 4, 16, 71, 19, 18], ⟨357, true, (35897/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [31, 41, 5, 17, 69, 4], ⟨379, true, (2087/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 42, 6, 18, 10, 4, 47], ⟨457, true, (150219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 24, 62, 64, 8, 12, 70], ⟨67, true, (126111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [33, 25, 63, 65, 62, 3, 1], ⟨567, true, (26173/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [32, 20, 62, 64, 65, 11], ⟨126, true, (4493/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 50, 55, 60, 24, 51, 48], ⟨579, true, (51677/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 48, 2, 21, 19, 82, 81], ⟨27, true, (60197/500000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (60197/500000)⟩, ⟨579, true, (51677/500000)⟩, ⟨126, true, (4493/25000)⟩, ⟨567, true, (26173/200000)⟩, ⟨67, true, (126111/1000000)⟩, ⟨457, true, (150219/1000000)⟩, ⟨379, true, (2087/12500)⟩, ⟨357, true, (35897/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [76, 44], ⟨89, true, (90513/200000)⟩⟩, ⟨.polynomial 35, [57, 4], ⟨35, true, (146143/200000)⟩⟩, ⟨.polynomial 36, [2, 76, 68], ⟨25, true, (153197/500000)⟩⟩, ⟨.polynomial 0, [49, 77, 10], ⟨37, false, (237889/500000)⟩⟩, ⟨.polynomial 37, [82, 8, 60], ⟨37, true, (312111/1000000)⟩⟩, ⟨.polynomial 1, [80, 79, 10], ⟨45, true, (336219/1000000)⟩⟩, ⟨.polynomial 38, [8, 71, 27], ⟨128, true, (29437/62500)⟩⟩, ⟨.polynomial 39, [64, 13, 15], ⟨139, true, (384153/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (384153/1000000)⟩, ⟨128, true, (29437/62500)⟩, ⟨45, true, (336219/1000000)⟩, ⟨37, true, (312111/1000000)⟩, ⟨37, false, (237889/500000)⟩, ⟨25, true, (153197/500000)⟩, ⟨35, true, (146143/200000)⟩, ⟨89, true, (90513/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [57, 16, 56], ⟨169, true, (310193/1000000)⟩⟩, ⟨.polynomial 41, [93, 83, 6, 4, 55], ⟨27, true, (60913/500000)⟩⟩, ⟨.polynomial 2, [5, 35, 86, 84, 56], ⟨79, true, (1863/15625)⟩⟩, ⟨.polynomial 3, [94, 26, 92, 79, 44], ⟨24, true, (63613/250000)⟩⟩, ⟨.polynomial 4, [80, 77, 79, 5, 47], ⟨126, true, (181323/1000000)⟩⟩, ⟨.polynomial 5, [11, 74, 90, 77, 60], ⟨358, true, (27151/200000)⟩⟩, ⟨.polynomial 9, [12, 72, 92, 73, 59], ⟨356, true, (214193/1000000)⟩⟩, ⟨.polynomial 42, [33, 1, 92, 74, 61], ⟨138, true, (262567/1000000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (262567/1000000)⟩, ⟨356, true, (214193/1000000)⟩, ⟨358, true, (27151/200000)⟩, ⟨126, true, (181323/1000000)⟩, ⟨24, true, (63613/250000)⟩, ⟨79, true, (1863/15625)⟩, ⟨27, true, (60913/500000)⟩, ⟨169, true, (310193/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [94, 8, 92, 74, 61], ⟨369, true, (169547/1000000)⟩⟩, ⟨.polynomial 43, [73, 42, 65, 15, 0, 91, 36], ⟨379, true, (171139/1000000)⟩⟩, ⟨.polynomial 17, [36, 85, 76, 6, 96, 86, 55], ⟨16, true, (185259/1000000)⟩⟩, ⟨.polynomial 44, [83, 101, 13, 88, 17, 86, 66], ⟨256, true, (141373/1000000)⟩⟩, ⟨.polynomial 19, [87, 4, 85, 83, 35, 78, 56], ⟨468, true, (92383/500000)⟩⟩, ⟨.polynomial 45, [98, 12, 49, 2, 20, 79, 64], ⟨168, true, (100897/500000)⟩⟩, ⟨.polynomial 26, [12, 96, 88], ⟨25, true, (153913/500000)⟩⟩, ⟨.polynomial 27, [69, 101, 8], ⟨56, false, (548761/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (548761/1000000)⟩, ⟨25, true, (153913/500000)⟩, ⟨168, true, (100897/500000)⟩, ⟨468, true, (92383/500000)⟩, ⟨256, true, (141373/1000000)⟩, ⟨16, true, (185259/1000000)⟩, ⟨379, true, (171139/1000000)⟩, ⟨369, true, (169547/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, false, (548761/1000000)⟩, ⟨25, true, (153913/500000)⟩, ⟨168, true, (100897/500000)⟩, ⟨468, true, (92383/500000)⟩, ⟨256, true, (141373/1000000)⟩, ⟨16, true, (185259/1000000)⟩, ⟨379, true, (171139/1000000)⟩, ⟨356, true, (214193/1000000)⟩, ⟨126, true, (181323/1000000)⟩, ⟨79, true, (1863/15625)⟩, ⟨169, true, (310193/1000000)⟩, ⟨45, true, (336219/1000000)⟩, ⟨37, true, (312111/1000000)⟩, ⟨37, false, (237889/500000)⟩, ⟨35, true, (146143/200000)⟩, ⟨89, true, (90513/200000)⟩, ⟨579, true, (51677/500000)⟩, ⟨567, true, (26173/200000)⟩, ⟨67, true, (126111/1000000)⟩, ⟨457, true, (150219/1000000)⟩, ⟨357, true, (35897/125000)⟩, ⟨59, true, (601/5000)⟩, ⟨359, true, (18853/100000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨346, true, (174519/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37792467013/100000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (98451997773/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 15, 18, 19, 20, 22, 23, 25, 27, 28, 29, 31, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [40, 12, 66], ⟨357, false, (450843/1000000)⟩⟩, ⟨.polynomial 28, [71, 6, 52], ⟨13, true, (371259/1000000)⟩⟩, ⟨.polynomial 31, [61, 59, 5], ⟨248, true, (185383/500000)⟩⟩, ⟨.polynomial 32, [11, 60, 5], ⟨128, true, (476117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [44, 24, 70, 16, 79, 5], ⟨27, true, (30587/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [18, 55, 23, 75, 16, 61, 24], ⟨456, true, (5713/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [41, 52, 70, 73, 79, 65, 14], ⟨267, true, (13111/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 24, 25, 73, 70, 51, 17], ⟨179, true, (8113/62500)⟩⟩]
def state9 : List Endpoint := [⟨179, true, (8113/62500)⟩, ⟨267, true, (13111/125000)⟩, ⟨456, true, (5713/31250)⟩, ⟨27, true, (30587/250000)⟩, ⟨128, true, (476117/1000000)⟩, ⟨248, true, (185383/500000)⟩, ⟨13, true, (371259/1000000)⟩, ⟨357, false, (450843/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 50, 17, 26, 22, 15, 30], ⟨357, true, (18471/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 51, 18, 27, 20, 3, 56], ⟨457, true, (159681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 34, 69, 71, 11, 24, 21], ⟨56, true, (187899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 35, 70, 72, 6, 23, 78], ⟨67, true, (134297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 36, 71, 73, 70, 3, 2], ⟨567, true, (133549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [42, 16, 70, 72, 73, 9], ⟨126, true, (182177/1000000)⟩⟩, ⟨.polynomial 35, [64, 1], ⟨35, true, (733399/1000000)⟩⟩, ⟨.polynomial 0, [55, 81, 6], ⟨37, false, (233709/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, false, (233709/500000)⟩, ⟨35, true, (733399/1000000)⟩, ⟨126, true, (182177/1000000)⟩, ⟨567, true, (133549/1000000)⟩, ⟨67, true, (134297/1000000)⟩, ⟨56, true, (187899/500000)⟩, ⟨457, true, (159681/1000000)⟩, ⟨357, true, (18471/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 37, [86, 4, 66], ⟨37, true, (320297/1000000)⟩⟩, ⟨.polynomial 1, [84, 83, 7], ⟨45, true, (345681/1000000)⟩⟩, ⟨.polynomial 47, [79, 11, 68], ⟨237, true, (36361/125000)⟩⟩, ⟨.polynomial 38, [5, 76, 21], ⟨128, true, (476971/1000000)⟩⟩, ⟨.polynomial 40, [63, 12, 62], ⟨169, true, (9869/31250)⟩⟩, ⟨.polynomial 2, [4, 42, 89, 87, 61], ⟨79, true, (60191/500000)⟩⟩, ⟨.polynomial 3, [96, 19, 94, 82, 49], ⟨24, true, (25603/100000)⟩⟩, ⟨.polynomial 4, [83, 80, 82, 3, 52], ⟨126, true, (182319/1000000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (182319/1000000)⟩, ⟨24, true, (25603/100000)⟩, ⟨79, true, (60191/500000)⟩, ⟨169, true, (9869/31250)⟩, ⟨128, true, (476971/1000000)⟩, ⟨237, true, (36361/125000)⟩, ⟨45, true, (345681/1000000)⟩, ⟨37, true, (320297/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 5, [9, 78, 93, 80, 65], ⟨358, true, (34017/250000)⟩⟩, ⟨.polynomial 9, [10, 76, 95, 77, 64], ⟨356, true, (42923/200000)⟩⟩, ⟨.polynomial 42, [24, 1, 95, 78, 66], ⟨138, true, (52961/200000)⟩⟩, ⟨.polynomial 48, [97, 33, 95, 77, 11], ⟨369, true, (43033/250000)⟩⟩, ⟨.polynomial 49, [17, 85, 90, 32, 53], ⟨26, true, (98091/1000000)⟩⟩, ⟨.polynomial 12, [12, 87, 95, 10, 28], ⟨27, true, (5043/40000)⟩⟩, ⟨.polynomial 43, [80, 51, 72, 15, 2, 96, 30], ⟨379, true, (173833/1000000)⟩⟩, ⟨.polynomial 17, [29, 90, 82, 8, 101, 91, 62], ⟨16, true, (187493/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (187493/1000000)⟩, ⟨379, true, (173833/1000000)⟩, ⟨27, true, (5043/40000)⟩, ⟨26, true, (98091/1000000)⟩, ⟨369, true, (43033/250000)⟩, ⟨138, true, (52961/200000)⟩, ⟨356, true, (42923/200000)⟩, ⟨358, true, (34017/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (187493/1000000)⟩, ⟨379, true, (173833/1000000)⟩, ⟨27, true, (5043/40000)⟩, ⟨26, true, (98091/1000000)⟩, ⟨138, true, (52961/200000)⟩, ⟨356, true, (42923/200000)⟩, ⟨358, true, (34017/250000)⟩, ⟨126, true, (182319/1000000)⟩, ⟨79, true, (60191/500000)⟩, ⟨169, true, (9869/31250)⟩, ⟨45, true, (345681/1000000)⟩, ⟨37, true, (320297/1000000)⟩, ⟨37, false, (233709/500000)⟩, ⟨35, true, (733399/1000000)⟩, ⟨567, true, (133549/1000000)⟩, ⟨67, true, (134297/1000000)⟩, ⟨457, true, (159681/1000000)⟩, ⟨357, true, (18471/62500)⟩, ⟨248, true, (185383/500000)⟩, ⟨13, true, (371259/1000000)⟩, ⟨89, true, (90513/200000)⟩, ⟨579, true, (51677/500000)⟩, ⟨59, true, (601/5000)⟩, ⟨359, true, (18853/100000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨346, true, (174519/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37792467013/100000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (98451997773/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 19, 20, 22, 23, 29, 30, 47, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 44, [57, 3, 10, 62, 13, 60, 42], ⟨256, true, (4491/31250)⟩⟩, ⟨.polynomial 19, [61, 5, 59, 57, 19, 53, 32], ⟨468, true, (46787/250000)⟩⟩, ⟨.polynomial 45, [71, 11, 26, 2, 22, 54, 40], ⟨168, true, (204247/1000000)⟩⟩, ⟨.polynomial 50, [74, 24, 60, 11, 13, 4, 44], ⟨479, true, (1499/10000)⟩⟩, ⟨.polynomial 51, [10, 12, 69, 5, 73, 25, 45], ⟨789, true, (3061/20000)⟩⟩, ⟨.polynomial 26, [7, 71, 64], ⟨25, true, (12483/40000)⟩⟩, ⟨.polynomial 52, [9, 69, 64], ⟨28, true, (284091/1000000)⟩⟩, ⟨.polynomial 53, [48, 26, 60], ⟨15, true, (146647/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (146647/1000000)⟩, ⟨28, true, (284091/1000000)⟩, ⟨25, true, (12483/40000)⟩, ⟨789, true, (3061/20000)⟩, ⟨479, true, (1499/10000)⟩, ⟨168, true, (204247/1000000)⟩, ⟨468, true, (46787/250000)⟩, ⟨256, true, (4491/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [49, 78, 13], ⟨56, false, (548339/1000000)⟩⟩, ⟨.polynomial 46, [50, 20, 75], ⟨357, false, (442657/1000000)⟩⟩, ⟨.polynomial 28, [80, 10, 62], ⟨13, true, (373493/1000000)⟩⟩, ⟨.polynomial 54, [78, 19, 7], ⟨49, true, (181641/500000)⟩⟩, ⟨.polynomial 31, [72, 70, 10], ⟨248, true, (93287/250000)⟩⟩, ⟨.polynomial 32, [20, 71, 10], ⟨128, true, (239783/500000)⟩⟩, ⟨.polynomial 55, [25, 53], ⟨78, true, (179733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [56, 32, 81, 26, 88, 9], ⟨27, true, (63441/500000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (63441/500000)⟩, ⟨78, true, (179733/1000000)⟩, ⟨128, true, (239783/500000)⟩, ⟨248, true, (93287/250000)⟩, ⟨49, true, (181641/500000)⟩, ⟨13, true, (373493/1000000)⟩, ⟨357, false, (442657/1000000)⟩, ⟨56, false, (548339/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [57, 33, 82, 27, 5, 8], ⟨17, true, (19091/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [29, 68, 32, 87, 27, 74, 33], ⟨456, true, (7491/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 65, 1, 85, 21, 78, 25], ⟨267, true, (26427/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 33, 34, 85, 83, 64, 28], ⟨179, true, (32697/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [53, 63, 28, 35, 33, 25, 43], ⟨357, true, (74049/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 64, 29, 36, 31, 3, 69], ⟨457, true, (81361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 47, 82, 84, 16, 35, 32], ⟨56, true, (380597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 48, 83, 85, 7, 34, 90], ⟨67, true, (34203/250000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (34203/250000)⟩, ⟨56, true, (380597/1000000)⟩, ⟨457, true, (81361/500000)⟩, ⟨357, true, (74049/250000)⟩, ⟨179, true, (32697/250000)⟩, ⟨267, true, (26427/250000)⟩, ⟨456, true, (7491/40000)⟩, ⟨17, true, (19091/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 49, 84, 86, 83, 3, 2], ⟨567, true, (134107/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [55, 23, 83, 85, 86, 11], ⟨126, true, (5711/31250)⟩⟩, ⟨.polynomial 35, [77, 1], ⟨35, true, (733957/1000000)⟩⟩, ⟨.polynomial 0, [68, 93, 6], ⟨37, false, (233379/500000)⟩⟩, ⟨.polynomial 37, [98, 4, 79], ⟨37, true, (80703/250000)⟩⟩, ⟨.polynomial 1, [96, 95, 7], ⟨45, true, (174361/500000)⟩⟩, ⟨.polynomial 56, [15, 38, 25], ⟨89, true, (90633/200000)⟩⟩, ⟨.polynomial 47, [93, 12, 82], ⟨237, true, (72927/250000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (72927/250000)⟩, ⟨89, true, (90633/200000)⟩, ⟨45, true, (174361/500000)⟩, ⟨37, true, (80703/250000)⟩, ⟨37, false, (233379/500000)⟩, ⟨35, true, (733957/1000000)⟩, ⟨126, true, (5711/31250)⟩, ⟨567, true, (134107/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [6, 90, 29], ⟨128, true, (479999/1000000)⟩⟩, ⟨.polynomial 40, [77, 13, 76], ⟨169, true, (79197/250000)⟩⟩, ⟨.polynomial 2, [5, 56, 102, 100, 75], ⟨79, true, (24147/200000)⟩⟩, ⟨.polynomial 3, [107, 22, 28, 96, 63], ⟨24, true, (260197/1000000)⟩⟩, ⟨.polynomial 4, [97, 94, 96, 3, 66], ⟨126, true, (22853/125000)⟩⟩, ⟨.polynomial 5, [10, 92, 106, 94, 79], ⟨358, true, (136133/1000000)⟩⟩, ⟨.polynomial 9, [11, 90, 108, 91, 78], ⟨356, true, (214703/1000000)⟩⟩, ⟨.polynomial 42, [28, 1, 108, 92, 80], ⟨138, true, (66297/250000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (66297/250000)⟩, ⟨356, true, (214703/1000000)⟩, ⟨358, true, (136133/1000000)⟩, ⟨126, true, (22853/125000)⟩, ⟨24, true, (260197/1000000)⟩, ⟨79, true, (24147/200000)⟩, ⟨169, true, (79197/250000)⟩, ⟨128, true, (479999/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨138, true, (66297/250000)⟩, ⟨356, true, (214703/1000000)⟩, ⟨358, true, (136133/1000000)⟩, ⟨126, true, (22853/125000)⟩, ⟨24, true, (260197/1000000)⟩, ⟨79, true, (24147/200000)⟩, ⟨169, true, (79197/250000)⟩, ⟨237, true, (72927/250000)⟩, ⟨89, true, (90633/200000)⟩, ⟨45, true, (174361/500000)⟩, ⟨37, true, (80703/250000)⟩, ⟨37, false, (233379/500000)⟩, ⟨35, true, (733957/1000000)⟩, ⟨567, true, (134107/1000000)⟩, ⟨67, true, (34203/250000)⟩, ⟨56, true, (380597/1000000)⟩, ⟨457, true, (81361/500000)⟩, ⟨357, true, (74049/250000)⟩, ⟨248, true, (93287/250000)⟩, ⟨49, true, (181641/500000)⟩, ⟨13, true, (373493/1000000)⟩, ⟨357, false, (442657/1000000)⟩, ⟨56, false, (548339/1000000)⟩, ⟨15, true, (146647/1000000)⟩, ⟨256, true, (4491/31250)⟩, ⟨379, true, (173833/1000000)⟩, ⟨579, true, (51677/500000)⟩, ⟨359, true, (18853/100000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨346, true, (174519/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (37792467013/100000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (98451997773/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31, 32, 39, 41, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [74, 25, 72, 55, 11], ⟨369, true, (10807/62500)⟩⟩, ⟨.polynomial 57, [5, 54, 10, 19, 40], ⟨245, true, (47843/200000)⟩⟩, ⟨.polynomial 58, [11, 51, 25, 54, 33], ⟨59, true, (24089/200000)⟩⟩, ⟨.polynomial 49, [18, 65, 70, 27, 33], ⟨26, true, (19889/200000)⟩⟩, ⟨.polynomial 12, [14, 67, 74, 11, 25], ⟨27, true, (129107/1000000)⟩⟩, ⟨.polynomial 43, [60, 2, 52, 17, 4, 75, 27], ⟨379, true, (34847/200000)⟩⟩, ⟨.polynomial 59, [4, 73, 59, 2, 24, 21, 39], ⟨46, true, (56809/250000)⟩⟩, ⟨.polynomial 17, [27, 71, 63, 11, 81, 72, 43], ⟨16, true, (188457/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (188457/1000000)⟩, ⟨46, true, (56809/250000)⟩, ⟨379, true, (34847/200000)⟩, ⟨27, true, (129107/1000000)⟩, ⟨26, true, (19889/200000)⟩, ⟨59, true, (24089/200000)⟩, ⟨245, true, (47843/200000)⟩, ⟨369, true, (10807/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [69, 4, 17, 74, 20, 72, 54], ⟨256, true, (144377/1000000)⟩⟩, ⟨.polynomial 19, [73, 9, 71, 69, 27, 65, 44], ⟨468, true, (187561/1000000)⟩⟩, ⟨.polynomial 45, [83, 16, 38, 2, 18, 66, 52], ⟨168, true, (1639/8000)⟩⟩, ⟨.polynomial 60, [69, 78, 30, 65, 83, 1, 57], ⟨689, true, (240599/1000000)⟩⟩, ⟨.polynomial 50, [87, 38, 73, 17, 21, 6, 57], ⟨479, true, (150741/1000000)⟩⟩, ⟨.polynomial 51, [15, 18, 82, 7, 86, 39, 58], ⟨789, true, (153347/1000000)⟩⟩, ⟨.polynomial 26, [9, 84, 77], ⟨25, true, (315107/1000000)⟩⟩, ⟨.polynomial 52, [11, 82, 77], ⟨28, true, (57089/200000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (57089/200000)⟩, ⟨25, true, (315107/1000000)⟩, ⟨789, true, (153347/1000000)⟩, ⟨479, true, (150741/1000000)⟩, ⟨689, true, (240599/1000000)⟩, ⟨168, true, (1639/8000)⟩, ⟨468, true, (187561/1000000)⟩, ⟨256, true, (144377/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [90, 9, 45], ⟨34, true, (98951/200000)⟩⟩, ⟨.polynomial 53, [62, 37, 74], ⟨15, true, (148881/1000000)⟩⟩, ⟨.polynomial 27, [63, 92, 19], ⟨56, false, (548251/1000000)⟩⟩, ⟨.polynomial 46, [64, 29, 89], ⟨357, false, (220071/500000)⟩⟩, ⟨.polynomial 28, [94, 12, 76], ⟨13, true, (374457/1000000)⟩⟩, ⟨.polynomial 31, [85, 83, 11], ⟨248, true, (373561/1000000)⟩⟩, ⟨.polynomial 32, [25, 84, 11], ⟨128, true, (480699/1000000)⟩⟩, ⟨.polynomial 55, [33, 66], ⟨78, true, (22643/125000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (22643/125000)⟩, ⟨128, true, (480699/1000000)⟩, ⟨248, true, (373561/1000000)⟩, ⟨13, true, (374457/1000000)⟩, ⟨357, false, (220071/500000)⟩, ⟨56, false, (548251/1000000)⟩, ⟨15, true, (148881/1000000)⟩, ⟨34, true, (98951/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [69, 41, 94, 34, 3, 6], ⟨17, true, (96833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [70, 42, 95, 35, 97, 22], ⟨79, true, (120827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [70, 82, 18, 100, 9, 86], ⟨346, true, (174911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 83, 19, 101, 96, 29, 77], ⟨568, true, (57589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 83, 42, 102, 37, 89, 44], ⟨456, true, (47137/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 45, 99, 100, 96, 19, 1], ⟨678, true, (66009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 81, 5, 101, 26, 94, 33], ⟨267, true, (52979/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [12, 44, 45, 101, 99, 80, 37], ⟨179, true, (130961/1000000)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (130961/1000000)⟩, ⟨267, true, (52979/500000)⟩, ⟨678, true, (66009/500000)⟩, ⟨456, true, (47137/250000)⟩, ⟨568, true, (57589/250000)⟩, ⟨346, true, (174911/1000000)⟩, ⟨79, true, (120827/1000000)⟩, ⟨17, true, (96833/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨179, true, (130961/1000000)⟩, ⟨267, true, (52979/500000)⟩, ⟨678, true, (66009/500000)⟩, ⟨456, true, (47137/250000)⟩, ⟨346, true, (174911/1000000)⟩, ⟨79, true, (120827/1000000)⟩, ⟨78, true, (22643/125000)⟩, ⟨128, true, (480699/1000000)⟩, ⟨248, true, (373561/1000000)⟩, ⟨13, true, (374457/1000000)⟩, ⟨357, false, (220071/500000)⟩, ⟨56, false, (548251/1000000)⟩, ⟨15, true, (148881/1000000)⟩, ⟨28, true, (57089/200000)⟩, ⟨25, true, (315107/1000000)⟩, ⟨789, true, (153347/1000000)⟩, ⟨479, true, (150741/1000000)⟩, ⟨689, true, (240599/1000000)⟩, ⟨168, true, (1639/8000)⟩, ⟨468, true, (187561/1000000)⟩, ⟨256, true, (144377/1000000)⟩, ⟨46, true, (56809/250000)⟩, ⟨27, true, (129107/1000000)⟩, ⟨356, true, (214703/1000000)⟩, ⟨45, true, (174361/500000)⟩, ⟨37, true, (80703/250000)⟩, ⟨35, true, (733957/1000000)⟩, ⟨67, true, (34203/250000)⟩, ⟨359, true, (18853/100000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨345, true, (72023/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 33, 41, 42, 44, 46, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 47, 5, 27, 26, 23, 28], ⟨357, true, (37043/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [38, 48, 6, 28, 25, 4, 52], ⟨457, true, (1023/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 6, 65, 67, 16, 28, 26], ⟨56, true, (383257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 7, 66, 68, 25, 28, 73], ⟨67, true, (137843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 8, 67, 69, 66, 3, 2], ⟨567, true, (134273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [39, 24, 66, 68, 69, 12], ⟨126, true, (9147/50000)⟩⟩, ⟨.polynomial 35, [60, 1], ⟨35, true, (734123/1000000)⟩⟩, ⟨.polynomial 62, [80, 28, 11], ⟨34, true, (495147/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (495147/1000000)⟩, ⟨35, true, (734123/1000000)⟩, ⟨126, true, (9147/50000)⟩, ⟨567, true, (134273/1000000)⟩, ⟨67, true, (137843/1000000)⟩, ⟨56, true, (383257/1000000)⟩, ⟨457, true, (1023/6250)⟩, ⟨357, true, (37043/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [53, 77, 7], ⟨37, false, (46661/100000)⟩⟩, ⟨.polynomial 37, [82, 5, 63], ⟨37, true, (323843/1000000)⟩⟩, ⟨.polynomial 1, [80, 79, 8], ⟨45, true, (4371/12500)⟩⟩, ⟨.polynomial 63, [81, 16, 27], ⟨49, true, (45571/125000)⟩⟩, ⟨.polynomial 56, [18, 17, 27], ⟨89, true, (227659/500000)⟩⟩, ⟨.polynomial 47, [78, 14, 67], ⟨237, true, (145979/500000)⟩⟩, ⟨.polynomial 38, [8, 75, 32], ⟨128, true, (96163/200000)⟩⟩, ⟨.polynomial 40, [63, 15, 62], ⟨169, true, (316961/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (316961/1000000)⟩, ⟨128, true, (96163/200000)⟩, ⟨237, true, (145979/500000)⟩, ⟨89, true, (227659/500000)⟩, ⟨49, true, (45571/125000)⟩, ⟨45, true, (4371/12500)⟩, ⟨37, true, (323843/1000000)⟩, ⟨37, false, (46661/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [90, 24, 29, 80, 48], ⟨24, true, (1633/6250)⟩⟩, ⟨.polynomial 4, [81, 78, 80, 2, 51], ⟨126, true, (2287/12500)⟩⟩, ⟨.polynomial 5, [11, 76, 90, 78, 64], ⟨358, true, (136153/1000000)⟩⟩, ⟨.polynomial 6, [11, 74, 92, 78, 63], ⟨346, true, (174973/1000000)⟩⟩, ⟨.polynomial 9, [13, 75, 93, 76, 64], ⟨356, true, (214729/1000000)⟩⟩, ⟨.polynomial 42, [30, 2, 93, 77, 66], ⟨138, true, (5307/20000)⟩⟩, ⟨.polynomial 57, [5, 74, 11, 30, 61], ⟨245, true, (240149/1000000)⟩⟩, ⟨.polynomial 64, [16, 75, 12, 4, 61], ⟨345, true, (18019/125000)⟩⟩]
def state24 : List Endpoint := [⟨345, true, (18019/125000)⟩, ⟨245, true, (240149/1000000)⟩, ⟨138, true, (5307/20000)⟩, ⟨356, true, (214729/1000000)⟩, ⟨346, true, (174973/1000000)⟩, ⟨358, true, (136153/1000000)⟩, ⟨126, true, (2287/12500)⟩, ⟨24, true, (1633/6250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [13, 73, 36, 75, 55], ⟨59, true, (121221/1000000)⟩⟩, ⟨.polynomial 11, [1, 74, 81, 76, 56], ⟨359, true, (47139/250000)⟩⟩, ⟨.polynomial 49, [23, 87, 92, 46, 56], ⟨26, true, (4003/40000)⟩⟩, ⟨.polynomial 12, [17, 89, 96, 13, 37], ⟨27, true, (26023/200000)⟩⟩, ⟨.polynomial 65, [30, 3, 45, 97, 75, 96, 39], ⟨789, true, (38429/250000)⟩⟩, ⟨.polynomial 59, [6, 95, 81, 2, 37, 26, 62], ⟨46, true, (114467/500000)⟩⟩, ⟨.polynomial 17, [39, 93, 85, 13, 103, 94, 66], ⟨16, true, (37753/200000)⟩⟩, ⟨.polynomial 44, [7, 4, 20, 96, 24, 94, 77], ⟨256, true, (28927/200000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (28927/200000)⟩, ⟨16, true, (37753/200000)⟩, ⟨46, true, (114467/500000)⟩, ⟨789, true, (38429/250000)⟩, ⟨27, true, (26023/200000)⟩, ⟨26, true, (4003/40000)⟩, ⟨359, true, (47139/250000)⟩, ⟨59, true, (121221/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨256, true, (28927/200000)⟩, ⟨16, true, (37753/200000)⟩, ⟨46, true, (114467/500000)⟩, ⟨789, true, (38429/250000)⟩, ⟨27, true, (26023/200000)⟩, ⟨26, true, (4003/40000)⟩, ⟨359, true, (47139/250000)⟩, ⟨59, true, (121221/1000000)⟩, ⟨345, true, (18019/125000)⟩, ⟨138, true, (5307/20000)⟩, ⟨356, true, (214729/1000000)⟩, ⟨346, true, (174973/1000000)⟩, ⟨126, true, (2287/12500)⟩, ⟨169, true, (316961/1000000)⟩, ⟨89, true, (227659/500000)⟩, ⟨49, true, (45571/125000)⟩, ⟨45, true, (4371/12500)⟩, ⟨37, true, (323843/1000000)⟩, ⟨37, false, (46661/100000)⟩, ⟨35, true, (734123/1000000)⟩, ⟨567, true, (134273/1000000)⟩, ⟨67, true, (137843/1000000)⟩, ⟨457, true, (1023/6250)⟩, ⟨357, true, (37043/125000)⟩, ⟨248, true, (373561/1000000)⟩, ⟨13, true, (374457/1000000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨45, false, (55276804567/100000000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨349, true, (819489847733/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 40, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [59, 9, 57, 56, 24, 52, 32], ⟨468, true, (93823/500000)⟩⟩, ⟨.polynomial 45, [69, 14, 27, 2, 15, 53, 40], ⟨168, true, (102627/500000)⟩⟩, ⟨.polynomial 66, [10, 64, 18, 52, 21, 1, 45], ⟨568, true, (14411/62500)⟩⟩, ⟨.polynomial 60, [57, 65, 18, 53, 70, 2, 46], ⟨689, true, (240823/1000000)⟩⟩, ⟨.polynomial 26, [8, 69, 62], ⟨25, true, (63223/200000)⟩⟩, ⟨.polynomial 52, [10, 67, 62], ⟨28, true, (11443/40000)⟩⟩, ⟨.polynomial 61, [75, 8, 17], ⟨34, true, (496907/1000000)⟩⟩, ⟨.polynomial 53, [49, 32, 60], ⟨15, true, (29969/200000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (29969/200000)⟩, ⟨34, true, (496907/1000000)⟩, ⟨28, true, (11443/40000)⟩, ⟨25, true, (63223/200000)⟩, ⟨689, true, (240823/1000000)⟩, ⟨568, true, (14411/62500)⟩, ⟨168, true, (102627/500000)⟩, ⟨468, true, (93823/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [50, 77, 18], ⟨56, false, (21929/40000)⟩⟩, ⟨.polynomial 46, [51, 26, 74], ⟨357, false, (439111/1000000)⟩⟩, ⟨.polynomial 28, [79, 11, 62], ⟨13, true, (74953/200000)⟩⟩, ⟨.polynomial 31, [70, 68, 10], ⟨248, true, (186823/500000)⟩⟩, ⟨.polynomial 32, [24, 69, 10], ⟨128, true, (240607/500000)⟩⟩, ⟨.polynomial 55, [30, 53], ⟨78, true, (181723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [56, 37, 79, 31, 3, 6], ⟨17, true, (97411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [57, 38, 80, 32, 82, 22], ⟨79, true, (60633/500000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (60633/500000)⟩, ⟨17, true, (97411/1000000)⟩, ⟨78, true, (181723/1000000)⟩, ⟨128, true, (240607/500000)⟩, ⟨248, true, (186823/500000)⟩, ⟨13, true, (74953/200000)⟩, ⟨357, false, (439111/1000000)⟩, ⟨56, false, (21929/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 68, 17, 85, 9, 72], ⟨346, true, (701/4000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [35, 68, 38, 86, 33, 25, 39], ⟨456, true, (189007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [56, 40, 83, 84, 80, 17, 15], ⟨678, true, (132069/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 66, 4, 85, 24, 78, 31], ⟨267, true, (106061/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 40, 41, 85, 83, 66, 33], ⟨179, true, (8187/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [55, 65, 5, 42, 40, 31, 27], ⟨357, true, (296419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 66, 6, 43, 38, 4, 70], ⟨457, true, (82027/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 6, 82, 84, 18, 42, 39], ⟨56, true, (384131/1000000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (384131/1000000)⟩, ⟨457, true, (82027/500000)⟩, ⟨357, true, (296419/1000000)⟩, ⟨179, true, (8187/62500)⟩, ⟨267, true, (106061/1000000)⟩, ⟨678, true, (132069/1000000)⟩, ⟨456, true, (189007/1000000)⟩, ⟨346, true, (701/4000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 7, 83, 85, 28, 41, 90], ⟨67, true, (2161/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 8, 84, 86, 83, 3, 2], ⟨567, true, (134341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [57, 25, 83, 85, 86, 13], ⟨126, true, (91513/500000)⟩⟩, ⟨.polynomial 35, [78, 1], ⟨35, true, (734191/1000000)⟩⟩, ⟨.polynomial 62, [97, 30, 11], ⟨34, true, (15537/31250)⟩⟩, ⟨.polynomial 0, [71, 94, 7], ⟨37, false, (93307/200000)⟩⟩, ⟨.polynomial 37, [99, 5, 81], ⟨37, true, (20269/62500)⟩⟩, ⟨.polynomial 1, [97, 96, 8], ⟨45, true, (175027/500000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (175027/500000)⟩, ⟨37, true, (20269/62500)⟩, ⟨37, false, (93307/200000)⟩, ⟨34, true, (15537/31250)⟩, ⟨35, true, (734191/1000000)⟩, ⟨126, true, (91513/500000)⟩, ⟨567, true, (134341/1000000)⟩, ⟨67, true, (2161/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨45, true, (175027/500000)⟩, ⟨37, true, (20269/62500)⟩, ⟨37, false, (93307/200000)⟩, ⟨34, true, (15537/31250)⟩, ⟨35, true, (734191/1000000)⟩, ⟨126, true, (91513/500000)⟩, ⟨567, true, (134341/1000000)⟩, ⟨67, true, (2161/15625)⟩, ⟨56, true, (384131/1000000)⟩, ⟨457, true, (82027/500000)⟩, ⟨357, true, (296419/1000000)⟩, ⟨179, true, (8187/62500)⟩, ⟨267, true, (106061/1000000)⟩, ⟨678, true, (132069/1000000)⟩, ⟨79, true, (60633/500000)⟩, ⟨78, true, (181723/1000000)⟩, ⟨248, true, (186823/500000)⟩, ⟨13, true, (74953/200000)⟩, ⟨357, false, (439111/1000000)⟩, ⟨56, false, (21929/40000)⟩, ⟨15, true, (29969/200000)⟩, ⟨28, true, (11443/40000)⟩, ⟨689, true, (240823/1000000)⟩, ⟨168, true, (102627/500000)⟩, ⟨256, true, (28927/200000)⟩, ⟨789, true, (38429/250000)⟩, ⟨345, true, (18019/125000)⟩, ⟨389, true, (185387/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨48, false, (645123/1000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨38, false, (11223704399/25000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (24675472327/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 24, 26, 28, 30, 32, 35, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [15, 14, 25], ⟨89, true, (91341/200000)⟩⟩, ⟨.polynomial 47, [61, 13, 52], ⟨237, true, (292061/1000000)⟩⟩, ⟨.polynomial 38, [7, 58, 25], ⟨128, true, (1504/3125)⟩⟩, ⟨.polynomial 40, [48, 14, 47], ⟨169, true, (4953/15625)⟩⟩, ⟨.polynomial 3, [73, 20, 25, 63, 34], ⟨24, true, (65443/250000)⟩⟩, ⟨.polynomial 4, [64, 61, 63, 2, 37], ⟨126, true, (183037/1000000)⟩⟩, ⟨.polynomial 5, [10, 60, 73, 32, 49], ⟨358, true, (68099/500000)⟩⟩, ⟨.polynomial 6, [10, 59, 75, 62, 48], ⟨346, true, (175293/1000000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (175293/1000000)⟩, ⟨358, true, (68099/500000)⟩, ⟨126, true, (183037/1000000)⟩, ⟨24, true, (65443/250000)⟩, ⟨169, true, (4953/15625)⟩, ⟨128, true, (1504/3125)⟩, ⟨237, true, (292061/1000000)⟩, ⟨89, true, (91341/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 9, [12, 60, 76, 61, 49], ⟨356, true, (214739/1000000)⟩⟩, ⟨.polynomial 42, [26, 2, 76, 62, 51], ⟨138, true, (265419/1000000)⟩⟩, ⟨.polynomial 57, [5, 59, 10, 26, 47], ⟨245, true, (120241/500000)⟩⟩, ⟨.polynomial 64, [15, 60, 11, 4, 47], ⟨345, true, (72121/500000)⟩⟩, ⟨.polynomial 58, [12, 58, 32, 60, 41], ⟨59, true, (121547/1000000)⟩⟩, ⟨.polynomial 11, [1, 59, 66, 61, 42], ⟨359, true, (94289/500000)⟩⟩, ⟨.polynomial 49, [22, 70, 75, 38, 42], ⟨26, true, (10029/100000)⟩⟩, ⟨.polynomial 12, [16, 72, 79, 13, 33], ⟨27, true, (6527/50000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (6527/50000)⟩, ⟨26, true, (10029/100000)⟩, ⟨359, true, (94289/500000)⟩, ⟨59, true, (121547/1000000)⟩, ⟨345, true, (72121/500000)⟩, ⟨245, true, (120241/500000)⟩, ⟨138, true, (265419/1000000)⟩, ⟨356, true, (214739/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [29, 3, 38, 80, 60, 79, 35], ⟨789, true, (153851/1000000)⟩⟩, ⟨.polynomial 59, [6, 78, 66, 2, 33, 25, 48], ⟨46, true, (229471/1000000)⟩⟩, ⟨.polynomial 17, [35, 76, 70, 13, 86, 77, 52], ⟨16, true, (94443/500000)⟩⟩, ⟨.polynomial 44, [7, 4, 19, 79, 23, 77, 62], ⟨256, true, (144737/1000000)⟩⟩, ⟨.polynomial 19, [78, 10, 76, 75, 36, 72, 53], ⟨468, true, (187669/1000000)⟩⟩, ⟨.polynomial 45, [88, 17, 48, 2, 20, 73, 60], ⟨168, true, (51363/250000)⟩⟩, ⟨.polynomial 66, [10, 83, 22, 72, 26, 1, 65], ⟨568, true, (230667/1000000)⟩⟩, ⟨.polynomial 26, [7, 87, 80], ⟨25, true, (15827/50000)⟩⟩]
def state32 : List Endpoint := [⟨25, true, (15827/50000)⟩, ⟨568, true, (230667/1000000)⟩, ⟨168, true, (51363/250000)⟩, ⟨468, true, (187669/1000000)⟩, ⟨256, true, (144737/1000000)⟩, ⟨16, true, (94443/500000)⟩, ⟨46, true, (229471/1000000)⟩, ⟨789, true, (153851/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [9, 85, 80], ⟨28, true, (28629/100000)⟩⟩, ⟨.polynomial 61, [93, 7, 17], ⟨34, true, (124441/250000)⟩⟩, ⟨.polynomial 53, [68, 43, 79], ⟨15, true, (150153/1000000)⟩⟩, ⟨.polynomial 27, [69, 95, 18], ⟨56, false, (109643/200000)⟩⟩, ⟨.polynomial 46, [70, 29, 92], ⟨357, false, (8773/20000)⟩⟩, ⟨.polynomial 28, [97, 10, 81], ⟨13, true, (187443/500000)⟩⟩, ⟨.polynomial 31, [88, 86, 9], ⟨248, true, (373669/1000000)⟩⟩, ⟨.polynomial 67, [11, 87, 8], ⟨258, true, (117101/250000)⟩⟩]
def state33 : List Endpoint := [⟨258, true, (117101/250000)⟩, ⟨248, true, (373669/1000000)⟩, ⟨13, true, (187443/500000)⟩, ⟨357, false, (8773/20000)⟩, ⟨56, false, (109643/200000)⟩, ⟨15, true, (150153/1000000)⟩, ⟨34, true, (124441/250000)⟩, ⟨28, true, (28629/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [26, 88, 10], ⟨128, true, (481489/1000000)⟩⟩, ⟨.polynomial 55, [34, 73], ⟨78, true, (181981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [76, 44, 98, 35, 4, 7], ⟨17, true, (97621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [77, 45, 99, 36, 101, 22], ⟨79, true, (24291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [77, 88, 17, 104, 10, 91], ⟨346, true, (21923/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 88, 44, 105, 37, 25, 46], ⟨456, true, (94609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [76, 85, 3, 103, 23, 96, 32], ⟨267, true, (1061/10000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 45, 46, 103, 101, 85, 35], ⟨179, true, (65499/500000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (65499/500000)⟩, ⟨267, true, (1061/10000)⟩, ⟨456, true, (94609/500000)⟩, ⟨346, true, (21923/125000)⟩, ⟨79, true, (24291/200000)⟩, ⟨17, true, (97621/1000000)⟩, ⟨78, true, (181981/1000000)⟩, ⟨128, true, (481489/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨179, true, (65499/500000)⟩, ⟨267, true, (1061/10000)⟩, ⟨456, true, (94609/500000)⟩, ⟨346, true, (21923/125000)⟩, ⟨79, true, (24291/200000)⟩, ⟨78, true, (181981/1000000)⟩, ⟨128, true, (481489/1000000)⟩, ⟨258, true, (117101/250000)⟩, ⟨248, true, (373669/1000000)⟩, ⟨13, true, (187443/500000)⟩, ⟨357, false, (8773/20000)⟩, ⟨15, true, (150153/1000000)⟩, ⟨28, true, (28629/100000)⟩, ⟨25, true, (15827/50000)⟩, ⟨168, true, (51363/250000)⟩, ⟨468, true, (187669/1000000)⟩, ⟨256, true, (144737/1000000)⟩, ⟨46, true, (229471/1000000)⟩, ⟨789, true, (153851/1000000)⟩, ⟨27, true, (6527/50000)⟩, ⟨359, true, (94289/500000)⟩, ⟨345, true, (72121/500000)⟩, ⟨356, true, (214739/1000000)⟩, ⟨45, true, (175027/500000)⟩, ⟨37, true, (20269/62500)⟩, ⟨35, true, (734191/1000000)⟩, ⟨67, true, (2161/15625)⟩, ⟨389, true, (185387/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨39, false, (4442010666631/5500000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 22, 23, 24, 26, 28, 31, 40, 41, 44, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [35, 42, 4, 26, 25, 22, 20], ⟨357, true, (296457/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 43, 5, 27, 24, 3, 47], ⟨457, true, (164211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 5, 58, 60, 15, 27, 25], ⟨56, true, (76899/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 6, 59, 61, 22, 27, 65], ⟨67, true, (69251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 7, 60, 62, 59, 3, 2], ⟨567, true, (13437/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [37, 20, 59, 61, 62, 11], ⟨126, true, (5721/31250)⟩⟩, ⟨.polynomial 35, [55, 1], ⟨35, true, (36711/50000)⟩⟩, ⟨.polynomial 62, [72, 24, 10], ⟨34, true, (99571/200000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (99571/200000)⟩, ⟨35, true, (36711/50000)⟩, ⟨126, true, (5721/31250)⟩, ⟨567, true, (13437/100000)⟩, ⟨67, true, (69251/500000)⟩, ⟨56, true, (76899/200000)⟩, ⟨457, true, (164211/1000000)⟩, ⟨357, true, (296457/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [48, 69, 7], ⟨37, false, (466497/1000000)⟩⟩, ⟨.polynomial 37, [74, 5, 58], ⟨37, true, (162251/500000)⟩⟩, ⟨.polynomial 1, [72, 71, 8], ⟨45, true, (350211/1000000)⟩⟩, ⟨.polynomial 56, [16, 15, 29], ⟨89, true, (457287/1000000)⟩⟩, ⟨.polynomial 47, [70, 13, 61], ⟨237, true, (2921/10000)⟩⟩, ⟨.polynomial 38, [7, 67, 27], ⟨128, true, (120381/250000)⟩⟩, ⟨.polynomial 40, [57, 14, 56], ⟨169, true, (158499/500000)⟩⟩, ⟨.polynomial 3, [81, 23, 27, 72, 45], ⟨24, true, (261939/1000000)⟩⟩]
def state36 : List Endpoint := [⟨24, true, (261939/1000000)⟩, ⟨169, true, (158499/500000)⟩, ⟨128, true, (120381/250000)⟩, ⟨237, true, (2921/10000)⟩, ⟨89, true, (457287/1000000)⟩, ⟨45, true, (350211/1000000)⟩, ⟨37, true, (162251/500000)⟩, ⟨37, false, (466497/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [73, 70, 72, 2, 48], ⟨126, true, (91539/500000)⟩⟩, ⟨.polynomial 5, [10, 69, 81, 38, 58], ⟨358, true, (136233/1000000)⟩⟩, ⟨.polynomial 6, [10, 68, 83, 71, 57], ⟨346, true, (175399/1000000)⟩⟩, ⟨.polynomial 9, [12, 69, 84, 70, 58], ⟨356, true, (26843/125000)⟩⟩, ⟨.polynomial 42, [29, 2, 84, 71, 60], ⟨138, true, (132727/500000)⟩⟩, ⟨.polynomial 68, [34, 68, 10, 28, 57], ⟨245, true, (9627/40000)⟩⟩, ⟨.polynomial 64, [15, 69, 11, 4, 58], ⟨345, true, (4509/31250)⟩⟩, ⟨.polynomial 58, [12, 67, 34, 69, 52], ⟨59, true, (6083/50000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (6083/50000)⟩, ⟨345, true, (4509/31250)⟩, ⟨245, true, (9627/40000)⟩, ⟨138, true, (132727/500000)⟩, ⟨356, true, (26843/125000)⟩, ⟨346, true, (175399/1000000)⟩, ⟨358, true, (136233/1000000)⟩, ⟨126, true, (91539/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 11, [1, 68, 75, 70, 53], ⟨359, true, (188589/1000000)⟩⟩, ⟨.polynomial 49, [22, 79, 84, 41, 53], ⟨26, true, (100379/1000000)⟩⟩, ⟨.polynomial 12, [16, 81, 87, 13, 36], ⟨27, true, (16341/125000)⟩⟩, ⟨.polynomial 59, [5, 86, 74, 1, 35, 24, 58], ⟨46, true, (45939/200000)⟩⟩, ⟨.polynomial 17, [37, 84, 78, 12, 93, 85, 62], ⟨16, true, (188929/1000000)⟩⟩, ⟨.polynomial 44, [6, 3, 18, 87, 22, 85, 70], ⟨256, true, (144781/1000000)⟩⟩, ⟨.polynomial 19, [86, 9, 84, 83, 38, 80, 63], ⟨468, true, (93839/500000)⟩⟩, ⟨.polynomial 45, [95, 16, 58, 2, 19, 81, 69], ⟨168, true, (205531/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (205531/1000000)⟩, ⟨468, true, (93839/500000)⟩, ⟨256, true, (144781/1000000)⟩, ⟨16, true, (188929/1000000)⟩, ⟨46, true, (45939/200000)⟩, ⟨27, true, (16341/125000)⟩, ⟨26, true, (100379/1000000)⟩, ⟨359, true, (188589/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨168, true, (205531/1000000)⟩, ⟨468, true, (93839/500000)⟩, ⟨256, true, (144781/1000000)⟩, ⟨16, true, (188929/1000000)⟩, ⟨46, true, (45939/200000)⟩, ⟨27, true, (16341/125000)⟩, ⟨26, true, (100379/1000000)⟩, ⟨359, true, (188589/1000000)⟩, ⟨59, true, (6083/50000)⟩, ⟨345, true, (4509/31250)⟩, ⟨356, true, (26843/125000)⟩, ⟨346, true, (175399/1000000)⟩, ⟨126, true, (91539/500000)⟩, ⟨169, true, (158499/500000)⟩, ⟨45, true, (350211/1000000)⟩, ⟨37, true, (162251/500000)⟩, ⟨37, false, (466497/1000000)⟩, ⟨35, true, (36711/50000)⟩, ⟨567, true, (13437/100000)⟩, ⟨67, true, (69251/500000)⟩, ⟨457, true, (164211/1000000)⟩, ⟨357, true, (296457/1000000)⟩, ⟨13, true, (187443/500000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 21, 22, 23, 25, 27, 28, 30, 31, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [9, 53, 14, 42, 17, 1, 35], ⟨568, true, (115353/500000)⟩⟩, ⟨.polynomial 26, [6, 56, 50], ⟨25, true, (39591/125000)⟩⟩, ⟨.polynomial 52, [8, 55, 50], ⟨28, true, (286379/1000000)⟩⟩, ⟨.polynomial 61, [62, 7, 14], ⟨34, true, (249047/500000)⟩⟩, ⟨.polynomial 53, [38, 26, 49], ⟨15, true, (75137/500000)⟩⟩, ⟨.polynomial 27, [39, 64, 15], ⟨56, false, (54821/100000)⟩⟩, ⟨.polynomial 46, [40, 21, 61], ⟨357, false, (109613/250000)⟩⟩, ⟨.polynomial 28, [66, 10, 51], ⟨13, true, (374929/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (374929/1000000)⟩, ⟨357, false, (109613/250000)⟩, ⟨56, false, (54821/100000)⟩, ⟨15, true, (75137/500000)⟩, ⟨34, true, (249047/500000)⟩, ⟨28, true, (286379/1000000)⟩, ⟨25, true, (39591/125000)⟩, ⟨568, true, (115353/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 31, [58, 56, 9], ⟨248, true, (186839/500000)⟩⟩, ⟨.polynomial 67, [11, 57, 8], ⟨258, true, (468487/1000000)⟩⟩, ⟨.polynomial 32, [22, 58, 10], ⟨128, true, (481609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [45, 32, 66, 26, 3, 6], ⟨17, true, (48853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [46, 33, 67, 27, 69, 20], ⟨79, true, (60763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 57, 16, 72, 9, 60], ⟨346, true, (43859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [30, 57, 33, 73, 28, 23, 34], ⟨456, true, (2958/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 54, 3, 71, 21, 65, 27], ⟨267, true, (53059/500000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (53059/500000)⟩, ⟨456, true, (2958/15625)⟩, ⟨346, true, (43859/250000)⟩, ⟨79, true, (60763/500000)⟩, ⟨17, true, (48853/500000)⟩, ⟨128, true, (481609/1000000)⟩, ⟨258, true, (468487/1000000)⟩, ⟨248, true, (186839/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 34, 35, 71, 70, 54, 29], ⟨179, true, (130999/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [47, 53, 4, 36, 34, 27, 24], ⟨357, true, (148237/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [48, 54, 5, 37, 32, 3, 58], ⟨457, true, (41069/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 5, 69, 71, 17, 36, 33], ⟨56, true, (192327/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 6, 70, 72, 25, 35, 76], ⟨67, true, (34647/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 7, 71, 73, 70, 3, 2], ⟨567, true, (134383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [49, 23, 70, 72, 73, 11], ⟨126, true, (45773/250000)⟩⟩, ⟨.polynomial 35, [66, 1], ⟨35, true, (734233/1000000)⟩⟩]
def state41 : List Endpoint := [⟨35, true, (734233/1000000)⟩, ⟨126, true, (45773/250000)⟩, ⟨567, true, (134383/1000000)⟩, ⟨67, true, (34647/250000)⟩, ⟨56, true, (192327/500000)⟩, ⟨457, true, (41069/250000)⟩, ⟨357, true, (148237/500000)⟩, ⟨179, true, (130999/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [83, 28, 10], ⟨34, true, (498131/1000000)⟩⟩, ⟨.polynomial 0, [59, 80, 7], ⟨37, false, (5831/12500)⟩⟩, ⟨.polynomial 37, [85, 5, 69], ⟨37, true, (81147/250000)⟩⟩, ⟨.polynomial 1, [83, 82, 8], ⟨45, true, (87569/250000)⟩⟩, ⟨.polynomial 47, [80, 12, 71], ⟨237, true, (146059/500000)⟩⟩, ⟨.polynomial 38, [6, 77, 29], ⟨128, true, (481623/1000000)⟩⟩, ⟨.polynomial 40, [67, 13, 66], ⟨169, true, (316999/1000000)⟩⟩, ⟨.polynomial 3, [91, 22, 28, 82, 56], ⟨24, true, (32751/125000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (32751/125000)⟩, ⟨169, true, (316999/1000000)⟩, ⟨128, true, (481623/1000000)⟩, ⟨237, true, (146059/500000)⟩, ⟨45, true, (87569/250000)⟩, ⟨37, true, (81147/250000)⟩, ⟨37, false, (5831/12500)⟩, ⟨34, true, (498131/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨24, true, (32751/125000)⟩, ⟨169, true, (316999/1000000)⟩, ⟨128, true, (481623/1000000)⟩, ⟨237, true, (146059/500000)⟩, ⟨45, true, (87569/250000)⟩, ⟨37, true, (81147/250000)⟩, ⟨37, false, (5831/12500)⟩, ⟨34, true, (498131/1000000)⟩, ⟨35, true, (734233/1000000)⟩, ⟨567, true, (134383/1000000)⟩, ⟨67, true, (34647/250000)⟩, ⟨56, true, (192327/500000)⟩, ⟨457, true, (41069/250000)⟩, ⟨357, true, (148237/500000)⟩, ⟨258, true, (468487/1000000)⟩, ⟨248, true, (186839/500000)⟩, ⟨13, true, (374929/1000000)⟩, ⟨357, false, (109613/250000)⟩, ⟨15, true, (75137/500000)⟩, ⟨25, true, (39591/125000)⟩, ⟨256, true, (144781/1000000)⟩, ⟨345, true, (4509/31250)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨248, false, (139571715927/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨14, false, (690911/1000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 22, 23, 24, 25, 27, 30, 34, 41, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 4, [50, 47, 49, 2, 26], ⟨126, true, (91547/500000)⟩⟩, ⟨.polynomial 5, [9, 46, 58, 22, 35], ⟨358, true, (109/800)⟩⟩, ⟨.polynomial 6, [9, 45, 60, 48, 34], ⟨346, true, (87721/500000)⟩⟩, ⟨.polynomial 9, [11, 46, 61, 47, 35], ⟨356, true, (107373/500000)⟩⟩, ⟨.polynomial 42, [20, 2, 61, 48, 37], ⟨138, true, (66367/250000)⟩⟩, ⟨.polynomial 68, [24, 45, 9, 19, 35], ⟨245, true, (240771/1000000)⟩⟩, ⟨.polynomial 64, [14, 46, 10, 4, 36], ⟨345, true, (36077/250000)⟩⟩, ⟨.polynomial 58, [11, 44, 25, 46, 30], ⟨59, true, (24341/200000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (24341/200000)⟩, ⟨345, true, (36077/250000)⟩, ⟨245, true, (240771/1000000)⟩, ⟨138, true, (66367/250000)⟩, ⟨356, true, (107373/500000)⟩, ⟨346, true, (87721/500000)⟩, ⟨358, true, (109/800)⟩, ⟨126, true, (91547/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [1, 45, 52, 47, 31], ⟨359, true, (94297/500000)⟩⟩, ⟨.polynomial 49, [20, 56, 61, 29, 31], ⟨26, true, (100417/1000000)⟩⟩, ⟨.polynomial 12, [15, 58, 64, 13, 27], ⟨27, true, (130809/1000000)⟩⟩, ⟨.polynomial 59, [5, 63, 51, 1, 26, 22, 36], ⟨46, true, (114897/500000)⟩⟩, ⟨.polynomial 17, [28, 61, 55, 12, 70, 62, 40], ⟨16, true, (94473/500000)⟩⟩, ⟨.polynomial 44, [6, 3, 17, 64, 21, 62, 47], ⟨256, true, (144799/1000000)⟩⟩, ⟨.polynomial 19, [63, 9, 61, 60, 29, 57, 41], ⟨468, true, (93841/500000)⟩⟩, ⟨.polynomial 66, [8, 67, 19, 56, 23, 0, 49], ⟨568, true, (230723/1000000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (230723/1000000)⟩, ⟨468, true, (93841/500000)⟩, ⟨256, true, (144799/1000000)⟩, ⟨16, true, (94473/500000)⟩, ⟨46, true, (114897/500000)⟩, ⟨27, true, (130809/1000000)⟩, ⟨26, true, (100417/1000000)⟩, ⟨359, true, (94297/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [5, 70, 64], ⟨25, true, (316809/1000000)⟩⟩, ⟨.polynomial 52, [7, 69, 64], ⟨28, true, (286417/1000000)⟩⟩, ⟨.polynomial 61, [76, 6, 15], ⟨34, true, (124559/250000)⟩⟩, ⟨.polynomial 53, [52, 35, 63], ⟨15, true, (150317/1000000)⟩⟩, ⟨.polynomial 27, [53, 78, 16], ⟨56, false, (34263/62500)⟩⟩, ⟨.polynomial 46, [54, 26, 75], ⟨357, false, (219183/500000)⟩⟩, ⟨.polynomial 28, [80, 9, 65], ⟨13, true, (187473/500000)⟩⟩, ⟨.polynomial 31, [72, 70, 8], ⟨248, true, (186841/500000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (186841/500000)⟩, ⟨13, true, (187473/500000)⟩, ⟨357, false, (219183/500000)⟩, ⟨56, false, (34263/62500)⟩, ⟨15, true, (150317/1000000)⟩, ⟨34, true, (124559/250000)⟩, ⟨28, true, (286417/1000000)⟩, ⟨25, true, (316809/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 67, [10, 71, 8], ⟨258, true, (234261/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [58, 38, 79, 30, 2, 5], ⟨17, true, (4887/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [59, 39, 80, 31, 82, 18], ⟨79, true, (24311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [59, 70, 14, 85, 8, 73], ⟨346, true, (175459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [34, 70, 38, 86, 32, 21, 40], ⟨456, true, (189351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 67, 3, 84, 19, 78, 28], ⟨267, true, (849/8000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 39, 40, 84, 83, 67, 31], ⟨179, true, (131/1000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [60, 66, 4, 41, 39, 27, 22], ⟨357, true, (296481/1000000)⟩⟩]
def state46 : List Endpoint := [⟨357, true, (296481/1000000)⟩, ⟨179, true, (131/1000)⟩, ⟨267, true, (849/8000)⟩, ⟨456, true, (189351/1000000)⟩, ⟨346, true, (175459/1000000)⟩, ⟨79, true, (24311/200000)⟩, ⟨17, true, (4887/50000)⟩, ⟨258, true, (234261/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨357, true, (296481/1000000)⟩, ⟨179, true, (131/1000)⟩, ⟨267, true, (849/8000)⟩, ⟨456, true, (189351/1000000)⟩, ⟨346, true, (175459/1000000)⟩, ⟨79, true, (24311/200000)⟩, ⟨258, true, (234261/500000)⟩, ⟨248, true, (186841/500000)⟩, ⟨13, true, (187473/500000)⟩, ⟨357, false, (219183/500000)⟩, ⟨15, true, (150317/1000000)⟩, ⟨28, true, (286417/1000000)⟩, ⟨25, true, (316809/1000000)⟩, ⟨256, true, (144799/1000000)⟩, ⟨46, true, (114897/500000)⟩, ⟨27, true, (130809/1000000)⟩, ⟨345, true, (36077/250000)⟩, ⟨45, true, (87569/250000)⟩, ⟨37, true, (81147/250000)⟩, ⟨35, true, (734233/1000000)⟩, ⟨67, true, (34647/250000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨258, false, (381792222557/500000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨58, false, (10048704937/12500000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 25, 36, 37, 40, 42, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [27, 32, 5, 20, 17, 3, 35], ⟨457, true, (10269/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [27, 5, 45, 47, 13, 20, 18], ⟨56, true, (192361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 6, 46, 48, 17, 20, 51], ⟨67, true, (69313/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 7, 47, 49, 46, 3, 2], ⟨567, true, (33597/250000)⟩⟩, ⟨.polynomial 35, [41, 0], ⟨35, true, (367119/500000)⟩⟩, ⟨.polynomial 62, [57, 19, 9], ⟨34, true, (498253/1000000)⟩⟩, ⟨.polynomial 0, [36, 54, 6], ⟨37, false, (466473/1000000)⟩⟩, ⟨.polynomial 37, [59, 4, 44], ⟨37, true, (162313/500000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (162313/500000)⟩, ⟨37, false, (466473/1000000)⟩, ⟨34, true, (498253/1000000)⟩, ⟨35, true, (367119/500000)⟩, ⟨567, true, (33597/250000)⟩, ⟨67, true, (69313/500000)⟩, ⟨56, true, (192361/500000)⟩, ⟨457, true, (10269/62500)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [57, 56, 7], ⟨45, true, (10947/31250)⟩⟩, ⟨.polynomial 47, [55, 11, 46], ⟨237, true, (2337/8000)⟩⟩, ⟨.polynomial 40, [43, 11, 42], ⟨169, true, (317/1000)⟩⟩, ⟨.polynomial 3, [64, 18, 22, 56, 34], ⟨24, true, (131019/500000)⟩⟩, ⟨.polynomial 5, [7, 52, 63, 28, 43], ⟨358, true, (68129/500000)⟩⟩, ⟨.polynomial 6, [7, 51, 65, 54, 42], ⟨346, true, (175461/1000000)⟩⟩, ⟨.polynomial 9, [9, 52, 66, 53, 43], ⟨356, true, (214747/1000000)⟩⟩, ⟨.polynomial 42, [23, 2, 66, 54, 45], ⟨138, true, (132737/500000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (132737/500000)⟩, ⟨356, true, (214747/1000000)⟩, ⟨346, true, (175461/1000000)⟩, ⟨358, true, (68129/500000)⟩, ⟨24, true, (131019/500000)⟩, ⟨169, true, (317/1000)⟩, ⟨237, true, (2337/8000)⟩, ⟨45, true, (10947/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [28, 52, 7, 22, 44], ⟨245, true, (60203/250000)⟩⟩, ⟨.polynomial 64, [12, 53, 8, 4, 45], ⟨345, true, (36079/250000)⟩⟩, ⟨.polynomial 58, [9, 52, 28, 53, 40], ⟨59, true, (60861/500000)⟩⟩, ⟨.polynomial 11, [1, 53, 58, 54, 41], ⟨359, true, (47149/250000)⟩⟩, ⟨.polynomial 49, [18, 62, 67, 33, 41], ⟨26, true, (100433/1000000)⟩⟩, ⟨.polynomial 12, [13, 64, 69, 11, 30], ⟨27, true, (32711/250000)⟩⟩, ⟨.polynomial 59, [5, 69, 58, 1, 29, 20, 46], ⟨46, true, (57459/250000)⟩⟩, ⟨.polynomial 17, [31, 67, 61, 11, 75, 68, 49], ⟨16, true, (188953/1000000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (188953/1000000)⟩, ⟨46, true, (57459/250000)⟩, ⟨27, true, (32711/250000)⟩, ⟨26, true, (100433/1000000)⟩, ⟨359, true, (47149/250000)⟩, ⟨59, true, (60861/500000)⟩, ⟨345, true, (36079/250000)⟩, ⟨245, true, (60203/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 44, [6, 3, 15, 70, 19, 68, 55], ⟨256, true, (144807/1000000)⟩⟩, ⟨.polynomial 19, [69, 9, 67, 66, 32, 63, 50], ⟨468, true, (187683/1000000)⟩⟩, ⟨.polynomial 26, [4, 74, 69], ⟨25, true, (79211/250000)⟩⟩, ⟨.polynomial 52, [6, 74, 69], ⟨28, true, (286433/1000000)⟩⟩, ⟨.polynomial 61, [80, 5, 14], ⟨34, true, (498297/1000000)⟩⟩, ⟨.polynomial 53, [59, 37, 68], ⟨15, true, (75167/500000)⟩⟩, ⟨.polynomial 28, [82, 6, 68], ⟨13, true, (374953/1000000)⟩⟩, ⟨.polynomial 31, [75, 73, 5], ⟨248, true, (373683/1000000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (373683/1000000)⟩, ⟨13, true, (374953/1000000)⟩, ⟨15, true, (75167/500000)⟩, ⟨34, true, (498297/1000000)⟩, ⟨28, true, (286433/1000000)⟩, ⟨25, true, (79211/250000)⟩, ⟨468, true, (187683/1000000)⟩, ⟨256, true, (144807/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨248, true, (373683/1000000)⟩, ⟨13, true, (374953/1000000)⟩, ⟨15, true, (75167/500000)⟩, ⟨34, true, (498297/1000000)⟩, ⟨28, true, (286433/1000000)⟩, ⟨25, true, (79211/250000)⟩, ⟨256, true, (144807/1000000)⟩, ⟨16, true, (188953/1000000)⟩, ⟨27, true, (32711/250000)⟩, ⟨359, true, (47149/250000)⟩, ⟨59, true, (60861/500000)⟩, ⟨345, true, (36079/250000)⟩, ⟨356, true, (214747/1000000)⟩, ⟨169, true, (317/1000)⟩, ⟨45, true, (10947/31250)⟩, ⟨37, true, (162313/500000)⟩, ⟨37, false, (466473/1000000)⟩, ⟨35, true, (367119/500000)⟩, ⟨67, true, (69313/500000)⟩, ⟨457, true, (10269/62500)⟩, ⟨357, true, (296481/1000000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨145, false, (38249/100000)⟩, ⟨128, false, (201896056587/250000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨69, false, (5497928514097/11000000000000)⟩, ⟨13, false, (295694017047/500000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨34, false, (398309357863/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63134279249/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 17, 21, 23, 24, 25, 27, 29, 31, 32, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [28, 20, 44, 15, 46, 10], ⟨79, true, (121567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [28, 35, 8, 49, 4, 38], ⟨346, true, (43867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [18, 35, 20, 50, 16, 13, 21], ⟨456, true, (23671/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [29, 33, 2, 21, 20, 15, 12], ⟨357, true, (74121/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [30, 34, 3, 22, 18, 1, 36], ⟨457, true, (32863/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [30, 3, 45, 47, 10, 22, 19], ⟨56, true, (24047/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 4, 46, 48, 14, 21, 51], ⟨67, true, (69321/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [32, 5, 47, 49, 46, 3, 2], ⟨567, true, (13439/100000)⟩⟩]
def state51 : List Endpoint := [⟨567, true, (13439/100000)⟩, ⟨67, true, (69321/500000)⟩, ⟨56, true, (24047/62500)⟩, ⟨457, true, (32863/200000)⟩, ⟨357, true, (74121/250000)⟩, ⟨456, true, (23671/125000)⟩, ⟨346, true, (43867/250000)⟩, ⟨79, true, (121567/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [41, 0], ⟨35, true, (4589/6250)⟩⟩, ⟨.polynomial 69, [37, 57, 3], ⟨356, false, (189101/500000)⟩⟩, ⟨.polynomial 37, [58, 3, 43], ⟨37, true, (162321/500000)⟩⟩, ⟨.polynomial 1, [56, 55, 6], ⟨45, true, (70063/200000)⟩⟩, ⟨.polynomial 3, [61, 12, 16, 53, 35], ⟨24, true, (5241/20000)⟩⟩, ⟨.polynomial 5, [4, 49, 60, 24, 42], ⟨358, true, (136261/1000000)⟩⟩, ⟨.polynomial 42, [15, 0, 61, 49, 42], ⟨138, true, (265477/1000000)⟩⟩, ⟨.polynomial 58, [3, 46, 17, 47, 37], ⟨59, true, (121729/1000000)⟩⟩]
def state52 : List Endpoint := [⟨59, true, (121729/1000000)⟩, ⟨138, true, (265477/1000000)⟩, ⟨358, true, (136261/1000000)⟩, ⟨24, true, (5241/20000)⟩, ⟨45, true, (70063/200000)⟩, ⟨37, true, (162321/500000)⟩, ⟨356, false, (189101/500000)⟩, ⟨35, true, (4589/6250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨59, true, (121729/1000000)⟩, ⟨138, true, (265477/1000000)⟩, ⟨24, true, (5241/20000)⟩, ⟨37, true, (162321/500000)⟩, ⟨356, false, (189101/500000)⟩, ⟨56, true, (24047/62500)⟩, ⟨357, true, (74121/250000)⟩, ⟨248, true, (373683/1000000)⟩, ⟨13, true, (374953/1000000)⟩, ⟨256, true, (144807/1000000)⟩, ⟨169, true, (317/1000)⟩, ⟨568, false, (490327008447/1000000000000)⟩, ⟨123, false, (6226967313/10000000000)⟩, ⟨234, false, (6174424179/10000000000)⟩, ⟨35, false, (427977/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61751/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (61751/100000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 3, 5, 6, 10, 12, 16, 17, 22, 29, 37, 40, 41, 44, 46, 47, 50, 52, 53, 54, 56, 57, 59, 60, 62, 63, 64, 65] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [5, 20, 23, 9, 11], ⟨26, true, (100441/1000000)⟩⟩, ⟨.polynomial 17, [9, 22, 18, 3, 28, 23, 14], ⟨16, true, (47239/250000)⟩⟩, ⟨.polynomial 19, [23, 3, 22, 21, 9, 19, 14], ⟨468, true, (46921/250000)⟩⟩, ⟨.polynomial 52, [2, 26, 23], ⟨28, true, (286441/1000000)⟩⟩, ⟨.polynomial 46, [18, 7, 28], ⟨357, false, (54789/125000)⟩⟩, ⟨.polynomial 28, [32, 3, 22], ⟨13, true, (93739/250000)⟩⟩, ⟨.polynomial 31, [27, 26, 3], ⟨248, true, (93421/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [21, 13, 31, 10, 32, 7], ⟨79, true, (30393/250000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (30393/250000)⟩, ⟨248, true, (93421/250000)⟩, ⟨13, true, (93739/250000)⟩, ⟨357, false, (54789/125000)⟩, ⟨28, true, (286441/1000000)⟩, ⟨468, true, (46921/250000)⟩, ⟨16, true, (47239/250000)⟩, ⟨26, true, (100441/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-286441/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-93739/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93421/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-317/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-162321/500000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((54789/125000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-30393/250000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (537289/390625)
end CoordinateRelation21
def factor21 : Polynomial := [((189101/500000),[4, 13]), ((12465723/12500000),[2, 13]), ((-189101/500000),[12]), ((-12465723/12500000),[2]), ((-537289/390625),[6, 13]), ((537289/390625),[6]), ((537289/390625),[7, 12]), ((-537289/390625),[4, 7])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (286441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((286441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (93739/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((93739/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93421/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93421/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨169, true, (317/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((317/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨37, true, (162321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((162321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (54789/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((54789/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (30393/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((30393/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (563/1000) (3049/10000) (537289/390625)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (563/1000) (317/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (317/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (189101/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((189101/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((217881/1000000),(411843/1000000)), ((147803/1000000),(64889/200000)), ((181747/250000),(21281/25000)), ((664261/1000000),(105887/125000)), ((664261/1000000),(21281/25000)), ((664261/1000000),(105887/125000)), ((430741/1000000),(572017/1000000)), ((17437/100000),(54993/200000)), ((121181/500000),(231109/500000)), ((120237/250000),(683169/1000000)), ((90877/100000),1), ((226289/1000000),(413481/1000000)), ((243017/1000000),(3589/6250)), ((221129/250000),1)]

def box0 : Box := [((19099/100000),(212591/500000)), ((138341/1000000),(184421/500000)), ((180489/250000),(427977/500000)), ((648069/1000000),(427977/500000)), ((61751/100000),(427977/500000)), ((314523/500000),(431619/500000)), ((403737/1000000),(594699/1000000)), ((159131/1000000),(280177/1000000)), ((201489/1000000),(478019/1000000)), ((450893/1000000),(5803/8000)), ((1793/2000),1), ((21439/100000),(17991/40000)), ((175943/1000000),(31657/55000)), ((873351/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(19099/100000)⟩, ⟨1,1,true,(138341/1000000)⟩, ⟨2,11,true,(21439/100000)⟩, ⟨3,2,true,(180489/250000)⟩, ⟨3,13,true,(873351/1000000)⟩, ⟨4,0,false,(212591/500000)⟩, ⟨4,5,true,(314523/500000)⟩, ⟨5,3,true,(648069/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((19099/100000),(212591/500000)), ((138341/1000000),(184421/500000)), ((180489/250000),(427521/500000)), ((648069/1000000),(427977/500000)), ((61751/100000),(427977/500000)), ((314523/500000),(431619/500000)), ((403737/1000000),(73711/125000)), ((163807/1000000),(280177/1000000)), ((201489/1000000),(237097/500000)), ((450893/1000000),(178997/250000)), ((112531/125000),1), ((21439/100000),(16891/40000)), ((20513/100000),(31657/55000)), ((873351/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(16891/40000)⟩, ⟨6,2,false,(427521/500000)⟩, ⟨6,10,true,(112531/125000)⟩, ⟨7,12,true,(20513/100000)⟩, ⟨8,6,false,(73711/125000)⟩, ⟨9,8,false,(237097/500000)⟩, ⟨10,9,false,(178997/250000)⟩, ⟨11,7,true,(163807/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((19099/100000),(212591/500000)), ((138341/1000000),(358217/1000000)), ((180489/250000),(427521/500000)), ((648069/1000000),(427977/500000)), ((61751/100000),(427521/500000)), ((648069/1000000),(107113/125000)), ((41189/100000),(73711/125000)), ((163807/1000000),(280177/1000000)), ((109843/500000),(237097/500000)), ((464749/1000000),(178997/250000)), ((112531/125000),1), ((21439/100000),(16891/40000)), ((20513/100000),(31657/55000)), ((873351/1000000),1)]
def cutGroup2 : List Cut := [⟨12,1,false,(358217/1000000)⟩, ⟨12,6,true,(41189/100000)⟩, ⟨13,9,true,(464749/1000000)⟩, ⟨14,8,true,(208861/1000000)⟩, ⟨15,8,true,(109843/500000)⟩, ⟨16,5,true,(648069/1000000)⟩, ⟨17,4,false,(427521/500000)⟩, ⟨18,5,false,(107113/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((3291/15625),(212591/500000)), ((1439/10000),(358217/1000000)), ((181399/250000),(427521/500000)), ((648069/1000000),(427521/500000)), ((648069/1000000),(427521/500000)), ((648069/1000000),(107113/125000)), ((41189/100000),(73711/125000)), ((163807/1000000),(54993/200000)), ((109843/500000),(237097/500000)), ((464749/1000000),(178997/250000)), ((112531/125000),1), ((222701/1000000),(16891/40000)), ((20513/100000),(31657/55000)), ((873351/1000000),1)]
def cutGroup3 : List Cut := [⟨19,1,true,(139657/1000000)⟩, ⟨20,3,false,(427521/500000)⟩, ⟨20,4,true,(648069/1000000)⟩, ⟨21,7,false,(54993/200000)⟩, ⟨0,0,true,(3291/15625)⟩, ⟨1,1,true,(1439/10000)⟩, ⟨2,11,true,(222701/1000000)⟩, ⟨3,2,true,(181399/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3291/15625),(418381/1000000)), ((1439/10000),(358217/1000000)), ((181399/250000),(13327/15625)), ((164799/250000),(427521/500000)), ((648069/1000000),(427521/500000)), ((649147/1000000),(107113/125000)), ((41189/100000),(73711/125000)), ((163807/1000000),(54993/200000)), ((109843/500000),(237097/500000)), ((464749/1000000),(178997/250000)), ((113229/125000),1), ((222701/1000000),(418547/1000000)), ((14179/62500),(31657/55000)), ((176099/200000),1)]
def cutGroup4 : List Cut := [⟨3,13,true,(176099/200000)⟩, ⟨4,0,false,(418381/1000000)⟩, ⟨4,5,true,(649147/1000000)⟩, ⟨5,3,true,(164799/250000)⟩, ⟨5,11,false,(418547/1000000)⟩, ⟨6,2,false,(13327/15625)⟩, ⟨6,10,true,(113229/125000)⟩, ⟨7,12,true,(14179/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3291/15625),(418381/1000000)), ((1439/10000),(170831/500000)), ((181399/250000),(13327/15625)), ((164799/250000),(427521/500000)), ((648069/1000000),(427521/500000)), ((649147/1000000),(107113/125000)), ((422917/1000000),(581351/1000000)), ((170041/1000000),(54993/200000)), ((233407/1000000),(468057/1000000)), ((475661/1000000),(694943/1000000)), ((113229/125000),1), ((222701/1000000),(418547/1000000)), ((14179/62500),(31657/55000)), ((176099/200000),1)]
def cutGroup5 : List Cut := [⟨8,6,false,(581351/1000000)⟩, ⟨9,8,false,(468057/1000000)⟩, ⟨10,9,false,(694943/1000000)⟩, ⟨11,7,true,(170041/1000000)⟩, ⟨12,1,false,(170831/500000)⟩, ⟨12,6,true,(422917/1000000)⟩, ⟨13,9,true,(475661/1000000)⟩, ⟨14,8,true,(233407/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((217881/1000000),(418381/1000000)), ((73393/500000),(170831/500000)), ((181399/250000),(13327/15625)), ((164799/250000),(851453/1000000)), ((164799/250000),(13327/15625)), ((164799/250000),(851453/1000000)), ((422917/1000000),(581351/1000000)), ((170041/1000000),(54993/200000)), ((233407/1000000),(468057/1000000)), ((475661/1000000),(694943/1000000)), ((113229/125000),1), ((222701/1000000),(418547/1000000)), ((14179/62500),(31657/55000)), ((176099/200000),1)]
def cutGroup6 : List Cut := [⟨16,5,true,(164799/250000)⟩, ⟨17,4,false,(13327/15625)⟩, ⟨22,3,false,(851453/1000000)⟩, ⟨18,5,false,(851453/1000000)⟩, ⟨19,1,true,(36281/250000)⟩, ⟨20,4,true,(164799/250000)⟩, ⟨0,0,true,(217881/1000000)⟩, ⟨1,1,true,(73393/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((217881/1000000),(411843/1000000)), ((73393/500000),(170831/500000)), ((181747/250000),(21281/25000)), ((664261/1000000),(851453/1000000)), ((164799/250000),(13327/15625)), ((164799/250000),(851453/1000000)), ((422917/1000000),(581351/1000000)), ((170041/1000000),(54993/200000)), ((233407/1000000),(468057/1000000)), ((475661/1000000),(694943/1000000)), ((90877/100000),1), ((226289/1000000),(413481/1000000)), ((14179/62500),(31657/55000)), ((221129/250000),1)]
def cutGroup7 : List Cut := [⟨2,11,true,(226289/1000000)⟩, ⟨3,2,true,(181747/250000)⟩, ⟨3,13,true,(221129/250000)⟩, ⟨4,0,false,(411843/1000000)⟩, ⟨5,3,true,(664261/1000000)⟩, ⟨5,11,false,(413481/1000000)⟩, ⟨6,2,false,(21281/25000)⟩, ⟨6,10,true,(90877/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((217881/1000000),(411843/1000000)), ((73393/500000),(64889/200000)), ((181747/250000),(21281/25000)), ((664261/1000000),(851453/1000000)), ((164799/250000),(13327/15625)), ((164799/250000),(851453/1000000)), ((430741/1000000),(572017/1000000)), ((17437/100000),(54993/200000)), ((233407/1000000),(231109/500000)), ((120237/250000),(683169/1000000)), ((90877/100000),1), ((226289/1000000),(413481/1000000)), ((243017/1000000),(31657/55000)), ((221129/250000),1)]
def cutGroup8 : List Cut := [⟨7,12,true,(243017/1000000)⟩, ⟨8,6,false,(572017/1000000)⟩, ⟨9,8,false,(231109/500000)⟩, ⟨10,9,false,(683169/1000000)⟩, ⟨11,7,true,(17437/100000)⟩, ⟨12,1,false,(64889/200000)⟩, ⟨12,6,true,(430741/1000000)⟩, ⟨13,9,true,(120237/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,8,true,(121181/500000)⟩, ⟨16,5,true,(664261/1000000)⟩, ⟨17,4,false,(21281/25000)⟩, ⟨22,3,false,(105887/125000)⟩, ⟨22,12,false,(3589/6250)⟩, ⟨18,5,false,(105887/125000)⟩, ⟨19,1,true,(147803/1000000)⟩, ⟨20,4,true,(664261/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-75026799453/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-236863321619/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-31021718883/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-35880688479/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((1542167487/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-25335630561/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-224063422287/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-27544654089/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-221916858137/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-24331/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12980280921/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2247934049/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-205480858287/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-12248130581/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-25813274099/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-189253723903/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((1279580917/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨139, false, (667239703/1000000000)⟩, ⟨356, false, (420499/1000000)⟩, ⟨135, false, (21281/25000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨56, false, (538582319189/1000000000000)⟩, ⟨15, false, (2678064883/5000000000)⟩, ⟨48, false, (620807/1000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (85397620319/200000000000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨469, true, (12980280921/50000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (13326849931/125000000000)⟩, ⟨456, true, (1176175939/7812500000)⟩, ⟨145, true, (19113/125000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (153590480173/500000000000)⟩, ⟨346, true, (150546293871/1000000000000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨345, true, (3719/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (46156264343/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (54363390869/500000000000)⟩, ⟨58, true, (53310510577/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (83835716549/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (701154324139/1000000000000)⟩, ⟨34, true, (6779923793/12500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (14192865157/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (45787318329/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((45787318329/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (335739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((335739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (667239703/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((667239703/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (420499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((420499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (21281/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((21281/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (156601280431/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((156601280431/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (367664117819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((367664117819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (529049862979/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((529049862979/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (74484833619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((74484833619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (74484833619/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((74484833619/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (472802298189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((472802298189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (97066736689/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((97066736689/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (538582319189/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((538582319189/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2678064883/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2678064883/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (620807/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((620807/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (125843/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((125843/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (24280308741/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((24280308741/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (790886963/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((790886963/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (5165466639/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((5165466639/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2678064883/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2678064883/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (21281/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((21281/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (19558694093/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((19558694093/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (85397620319/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-85397620319/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (80642140571/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-80642140571/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (12980280921/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12980280921/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (13326849931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-13326849931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (1176175939/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1176175939/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (19113/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-19113/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (84231526151/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-84231526151/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (153590480173/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-153590480173/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (150546293871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-150546293871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (664261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-664261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3719/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3719/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (46156264343/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-46156264343/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (664261/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-664261/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (54363390869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-54363390869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (53310510577/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-53310510577/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (83835716549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-83835716549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (701154324139/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-701154324139/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (6779923793/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-6779923793/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (14192865157/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-14192865157/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [[(-1,[24, 268]), (1,[26, 248]), (-1,[28, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(1,[13, 368]), (-1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (-1,[679, 15]), (1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [[(-1,[45, 679]), (1,[457, 69]), (-1,[57, 469]), (-1,[47, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 35], ⟨567, false, (25139/100000)⟩⟩, ⟨.polynomial 1, [21, 63, 58], ⟨357, false, (11981/25000)⟩⟩, ⟨.polynomial 2, [65, 57, 40], ⟨13, true, (147363/500000)⟩⟩, ⟨.polynomial 3, [62, 60, 35], ⟨45, true, (146307/500000)⟩⟩, ⟨.polynomial 4, [56, 53, 46], ⟨234, true, (168273/500000)⟩⟩, ⟨.polynomial 5, [73, 50, 71, 54, 12], ⟨26, true, (49471/500000)⟩⟩, ⟨.polynomial 6, [56, 51, 55, 52, 13], ⟨126, true, (12369/62500)⟩⟩, ⟨.polynomial 7, [71, 47, 68, 51, 28], ⟨358, true, (68199/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (68199/500000)⟩, ⟨126, true, (12369/62500)⟩, ⟨26, true, (49471/500000)⟩, ⟨234, true, (168273/500000)⟩, ⟨45, true, (146307/500000)⟩, ⟨13, true, (147363/500000)⟩, ⟨357, false, (11981/25000)⟩, ⟨567, false, (25139/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 46, 71, 51, 27], ⟨346, true, (104757/500000)⟩⟩, ⟨.polynomial 9, [6, 49, 70, 52, 30], ⟨138, true, (135961/500000)⟩⟩, ⟨.polynomial 10, [74, 48, 73, 49, 13], ⟨13, true, (38013/125000)⟩⟩, ⟨.polynomial 10, [75, 49, 74, 50, 30], ⟨356, true, (119373/500000)⟩⟩, ⟨.polynomial 11, [75, 2, 73, 50, 31], ⟨368, true, (47829/500000)⟩⟩, ⟨.polynomial 12, [76, 49, 73, 51, 32], ⟨369, true, (10559/62500)⟩⟩, ⟨.polynomial 13, [82, 55, 73, 9, 35], ⟨247, true, (151459/1000000)⟩⟩, ⟨.polynomial 14, [59, 40, 54, 45, 16], ⟨359, true, (28483/125000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (28483/125000)⟩, ⟨247, true, (151459/1000000)⟩, ⟨369, true, (10559/62500)⟩, ⟨368, true, (47829/500000)⟩, ⟨356, true, (119373/500000)⟩, ⟨13, true, (38013/125000)⟩, ⟨138, true, (135961/500000)⟩, ⟨346, true, (104757/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [49, 41, 46, 43, 17], ⟨569, true, (9587/62500)⟩⟩, ⟨.polynomial 16, [48, 42, 47, 43, 18], ⟨589, true, (144037/1000000)⟩⟩, ⟨.polynomial 17, [80, 65, 75, 69, 16], ⟨27, true, (108283/1000000)⟩⟩, ⟨.polynomial 18, [79, 44, 73, 3, 21], ⟨59, true, (128489/1000000)⟩⟩, ⟨.polynomial 19, [44, 0, 42, 78, 43, 77, 32], ⟨179, true, (24829/250000)⟩⟩, ⟨.polynomial 20, [10, 70, 59, 89, 84, 71, 30], ⟨16, true, (48859/250000)⟩⟩, ⟨.polynomial 21, [85, 7, 57, 90, 84, 71, 31], ⟨67, true, (27871/250000)⟩⟩, ⟨.polynomial 22, [19, 68, 54, 17, 79, 72, 37], ⟨256, true, (69259/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (69259/500000)⟩, ⟨67, true, (27871/250000)⟩, ⟨16, true, (48859/250000)⟩, ⟨179, true, (24829/250000)⟩, ⟨59, true, (128489/1000000)⟩, ⟨27, true, (108283/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨569, true, (9587/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 14, 69, 67, 72, 62, 32], ⟨468, true, (23707/125000)⟩⟩, ⟨.polynomial 24, [17, 3, 81, 63, 86, 52, 45], ⟨168, true, (221713/1000000)⟩⟩, ⟨.polynomial 25, [65, 48, 51, 61, 10, 50, 25], ⟨139, true, (91997/250000)⟩⟩, ⟨.polynomial 25, [66, 49, 52, 62, 11, 51, 29], ⟨567, true, (138643/1000000)⟩⟩, ⟨.polynomial 26, [92, 50, 85, 14, 90, 11, 38], ⟨357, true, (8177/31250)⟩⟩, ⟨.polynomial 27, [25, 51, 86, 57, 88, 12, 39], ⟨457, true, (138793/1000000)⟩⟩, ⟨.polynomial 28, [11, 87, 77], ⟨25, true, (294283/1000000)⟩⟩, ⟨.polynomial 29, [25, 84, 76], ⟨28, true, (142471/500000)⟩⟩]
def state3 : List Endpoint := [⟨28, true, (142471/500000)⟩, ⟨25, true, (294283/1000000)⟩, ⟨457, true, (138793/1000000)⟩, ⟨357, true, (8177/31250)⟩, ⟨567, true, (138643/1000000)⟩, ⟨139, true, (91997/250000)⟩, ⟨168, true, (221713/1000000)⟩, ⟨468, true, (23707/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [52, 95, 20], ⟨56, false, (259747/500000)⟩⟩, ⟨.polynomial 31, [96, 11, 71], ⟨13, true, (95359/250000)⟩⟩, ⟨.polynomial 32, [97, 11, 69], ⟨37, true, (74371/250000)⟩⟩, ⟨.polynomial 33, [98, 88, 22], ⟨38, true, (140829/500000)⟩⟩, ⟨.polynomial 34, [95, 93, 6], ⟨45, true, (324793/1000000)⟩⟩, ⟨.polynomial 35, [86, 82, 12], ⟨248, true, (46957/125000)⟩⟩, ⟨.polynomial 36, [31, 83, 12], ⟨128, true, (512617/1000000)⟩⟩, ⟨.polynomial 37, [63, 18, 61], ⟨169, true, (71329/250000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (71329/250000)⟩, ⟨128, true, (512617/1000000)⟩, ⟨248, true, (46957/125000)⟩, ⟨45, true, (324793/1000000)⟩, ⟨38, true, (140829/500000)⟩, ⟨37, true, (74371/250000)⟩, ⟨13, true, (95359/250000)⟩, ⟨56, false, (259747/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (71329/250000)⟩, ⟨128, true, (512617/1000000)⟩, ⟨248, true, (46957/125000)⟩, ⟨45, true, (324793/1000000)⟩, ⟨38, true, (140829/500000)⟩, ⟨37, true, (74371/250000)⟩, ⟨13, true, (95359/250000)⟩, ⟨56, false, (259747/500000)⟩, ⟨28, true, (142471/500000)⟩, ⟨25, true, (294283/1000000)⟩, ⟨357, true, (8177/31250)⟩, ⟨567, true, (138643/1000000)⟩, ⟨139, true, (91997/250000)⟩, ⟨168, true, (221713/1000000)⟩, ⟨468, true, (23707/125000)⟩, ⟨256, true, (69259/500000)⟩, ⟨67, true, (27871/250000)⟩, ⟨16, true, (48859/250000)⟩, ⟨59, true, (128489/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨359, true, (28483/125000)⟩, ⟨356, true, (119373/500000)⟩, ⟨138, true, (135961/500000)⟩, ⟨346, true, (104757/500000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨135, false, (21281/25000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨15, false, (2678064883/5000000000)⟩, ⟨48, false, (620807/1000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (85397620319/200000000000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (19113/125000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨345, true, (3719/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (53310510577/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (83835716549/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (701154324139/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (14192865157/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 28, 30, 31, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 74, 75, 77, 78, 79, 80, 83, 84, 85, 87, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 103, 104, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [41, 10, 67, 5, 75, 9], ⟨27, true, (113003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [42, 11, 68, 6, 71, 19], ⟨79, true, (30181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [43, 12, 69, 7, 70, 57], ⟨157, true, (3129/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [43, 57, 20, 74, 7, 25], ⟨368, true, (96119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [44, 58, 21, 75, 74, 16], ⟨369, true, (36879/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 59, 22, 76, 8, 63, 56], ⟨456, true, (45011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [46, 60, 23, 77, 40, 32], ⟨156, false, (324317/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [14, 18, 23, 74, 72, 52, 7], ⟨179, true, (31857/250000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (31857/250000)⟩, ⟨156, false, (324317/500000)⟩, ⟨456, true, (45011/250000)⟩, ⟨369, true, (36879/200000)⟩, ⟨368, true, (96119/1000000)⟩, ⟨157, true, (3129/25000)⟩, ⟨79, true, (30181/250000)⟩, ⟨27, true, (113003/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 51, 6, 24, 80, 29, 28], ⟨357, true, (161869/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [41, 52, 7, 25, 79, 4], ⟨379, true, (22949/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [42, 53, 8, 26, 13, 4, 59], ⟨457, true, (160819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 34, 72, 74, 10, 16, 80], ⟨67, true, (131947/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 35, 73, 75, 72, 3, 1], ⟨567, true, (34899/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [42, 27, 72, 74, 87, 21], ⟨26, true, (99987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [43, 28, 73, 75, 76, 15], ⟨126, true, (206879/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 59, 2, 12, 24, 88, 1], ⟨27, true, (123207/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (123207/1000000)⟩, ⟨126, true, (206879/1000000)⟩, ⟨26, true, (99987/1000000)⟩, ⟨567, true, (34899/250000)⟩, ⟨67, true, (131947/1000000)⟩, ⟨457, true, (160819/1000000)⟩, ⟨379, true, (22949/125000)⟩, ⟨357, true, (161869/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [68, 3], ⟨35, true, (369723/500000)⟩⟩, ⟨.polynomial 38, [1, 84, 77], ⟨25, true, (309207/1000000)⟩⟩, ⟨.polynomial 39, [4, 82, 77], ⟨28, true, (285987/1000000)⟩⟩, ⟨.polynomial 1, [60, 86, 10], ⟨37, false, (217251/500000)⟩⟩, ⟨.polynomial 40, [91, 8, 72], ⟨37, true, (317947/1000000)⟩⟩, ⟨.polynomial 41, [92, 85, 17], ⟨38, true, (282119/1000000)⟩⟩, ⟨.polynomial 3, [91, 89, 11], ⟨45, true, (346819/1000000)⟩⟩, ⟨.polynomial 42, [90, 11, 10], ⟨56, true, (364543/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (364543/1000000)⟩, ⟨45, true, (346819/1000000)⟩, ⟨38, true, (282119/1000000)⟩, ⟨37, true, (317947/1000000)⟩, ⟨37, false, (217251/500000)⟩, ⟨28, true, (285987/1000000)⟩, ⟨25, true, (309207/1000000)⟩, ⟨35, true, (369723/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨56, true, (364543/1000000)⟩, ⟨45, true, (346819/1000000)⟩, ⟨38, true, (282119/1000000)⟩, ⟨37, true, (317947/1000000)⟩, ⟨37, false, (217251/500000)⟩, ⟨28, true, (285987/1000000)⟩, ⟨25, true, (309207/1000000)⟩, ⟨35, true, (369723/500000)⟩, ⟨126, true, (206879/1000000)⟩, ⟨67, true, (131947/1000000)⟩, ⟨457, true, (160819/1000000)⟩, ⟨379, true, (22949/125000)⟩, ⟨357, true, (161869/500000)⟩, ⟨179, true, (31857/250000)⟩, ⟨248, true, (46957/125000)⟩, ⟨13, true, (95359/250000)⟩, ⟨56, false, (259747/500000)⟩, ⟨168, true, (221713/1000000)⟩, ⟨256, true, (69259/500000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨346, true, (104757/500000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨48, false, (620807/1000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (85397620319/200000000000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨345, true, (3719/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (53310510577/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (83835716549/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 26, 30, 31, 37, 39, 43, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [8, 53, 17], ⟨128, true, (65199/125000)⟩⟩, ⟨.polynomial 44, [48, 12, 14], ⟨139, true, (20201/50000)⟩⟩, ⟨.polynomial 45, [68, 62, 8, 5, 38], ⟨27, true, (31413/250000)⟩⟩, ⟨.polynomial 46, [68, 17, 8, 59, 26], ⟨24, true, (287233/1000000)⟩⟩, ⟨.polynomial 6, [60, 57, 59, 3, 29], ⟨126, true, (208457/1000000)⟩⟩, ⟨.polynomial 7, [12, 55, 7, 57, 42], ⟨358, true, (141543/1000000)⟩⟩, ⟨.polynomial 10, [13, 54, 70, 55, 41], ⟨356, true, (122697/500000)⟩⟩, ⟨.polynomial 47, [22, 1, 9, 56, 43], ⟨138, true, (286753/1000000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (286753/1000000)⟩, ⟨356, true, (122697/500000)⟩, ⟨358, true, (141543/1000000)⟩, ⟨126, true, (208457/1000000)⟩, ⟨24, true, (287233/1000000)⟩, ⟨27, true, (31413/250000)⟩, ⟨139, true, (20201/50000)⟩, ⟨128, true, (65199/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [72, 0, 10, 56, 43], ⟨368, true, (49387/500000)⟩⟩, ⟨.polynomial 12, [73, 7, 72, 57, 44], ⟨369, true, (47663/250000)⟩⟩, ⟨.polynomial 48, [17, 55, 11, 4, 39], ⟨345, true, (75887/500000)⟩⟩, ⟨.polynomial 49, [12, 51, 72, 55, 33], ⟨59, true, (71257/500000)⟩⟩, ⟨.polynomial 14, [1, 52, 61, 56, 34], ⟨359, true, (228699/1000000)⟩⟩, ⟨.polynomial 50, [13, 66, 71, 31, 34], ⟨26, true, (51089/500000)⟩⟩, ⟨.polynomial 51, [60, 2, 52, 21, 4, 74, 30], ⟨379, true, (192019/1000000)⟩⟩, ⟨.polynomial 20, [30, 70, 63, 11, 79, 71, 42], ⟨16, true, (208033/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (208033/1000000)⟩, ⟨379, true, (192019/1000000)⟩, ⟨26, true, (51089/500000)⟩, ⟨359, true, (228699/1000000)⟩, ⟨59, true, (71257/500000)⟩, ⟨345, true, (75887/500000)⟩, ⟨369, true, (47663/250000)⟩, ⟨368, true, (49387/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [5, 2, 17, 73, 23, 71, 53], ⟨256, true, (148949/1000000)⟩⟩, ⟨.polynomial 23, [72, 9, 70, 68, 31, 65, 43], ⟨468, true, (12941/62500)⟩⟩, ⟨.polynomial 24, [12, 2, 77, 66, 20, 60, 54], ⟨168, true, (226467/1000000)⟩⟩, ⟨.polynomial 28, [16, 79, 73], ⟨25, true, (77913/250000)⟩⟩, ⟨.polynomial 29, [6, 78, 73], ⟨28, true, (144089/500000)⟩⟩, ⟨.polynomial 53, [57, 36, 70], ⟨15, true, (12753/62500)⟩⟩, ⟨.polynomial 30, [58, 86, 15], ⟨56, false, (256423/500000)⟩⟩, ⟨.polynomial 54, [59, 26, 83], ⟨357, false, (440293/1000000)⟩⟩]
def state10 : List Endpoint := [⟨357, false, (440293/1000000)⟩, ⟨56, false, (256423/500000)⟩, ⟨15, true, (12753/62500)⟩, ⟨28, true, (144089/500000)⟩, ⟨25, true, (77913/250000)⟩, ⟨168, true, (226467/1000000)⟩, ⟨468, true, (12941/62500)⟩, ⟨256, true, (148949/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [88, 8, 72], ⟨13, true, (394033/1000000)⟩⟩, ⟨.polynomial 33, [89, 83, 16], ⟨38, true, (142387/500000)⟩⟩, ⟨.polynomial 35, [81, 79, 8], ⟨248, true, (12283/31250)⟩⟩, ⟨.polynomial 36, [22, 80, 8], ⟨128, true, (131981/250000)⟩⟩, ⟨.polynomial 55, [31, 62], ⟨78, true, (189513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [65, 41, 89, 32, 95, 9], ⟨27, true, (25313/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [66, 42, 90, 33, 5, 8], ⟨17, true, (119263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [67, 43, 91, 34, 94, 19], ⟨79, true, (129051/1000000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (129051/1000000)⟩, ⟨17, true, (119263/1000000)⟩, ⟨27, true, (25313/200000)⟩, ⟨78, true, (189513/1000000)⟩, ⟨128, true, (131981/250000)⟩, ⟨248, true, (12283/31250)⟩, ⟨38, true, (142387/500000)⟩, ⟨13, true, (394033/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [67, 80, 16, 96, 6, 24], ⟨368, true, (19847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 81, 17, 97, 92, 27, 74], ⟨568, true, (259093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [38, 80, 43, 98, 35, 23, 44], ⟨456, true, (195457/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 78, 4, 97, 21, 90, 30], ⟨267, true, (111421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [64, 74, 4, 45, 43, 29, 23], ⟨357, true, (333719/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [65, 75, 5, 46, 38, 2, 81], ⟨457, true, (170891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [66, 76, 6, 47, 97, 4, 57], ⟨578, true, (25197/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 59, 94, 96, 19, 46, 40], ⟨56, true, (383907/1000000)⟩⟩]
def state12 : List Endpoint := [⟨56, true, (383907/1000000)⟩, ⟨578, true, (25197/100000)⟩, ⟨457, true, (170891/1000000)⟩, ⟨357, true, (333719/1000000)⟩, ⟨267, true, (111421/1000000)⟩, ⟨456, true, (195457/1000000)⟩, ⟨568, true, (259093/1000000)⟩, ⟨368, true, (19847/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨56, true, (383907/1000000)⟩, ⟨578, true, (25197/100000)⟩, ⟨457, true, (170891/1000000)⟩, ⟨357, true, (333719/1000000)⟩, ⟨267, true, (111421/1000000)⟩, ⟨368, true, (19847/200000)⟩, ⟨27, true, (25313/200000)⟩, ⟨78, true, (189513/1000000)⟩, ⟨128, true, (131981/250000)⟩, ⟨248, true, (12283/31250)⟩, ⟨13, true, (394033/1000000)⟩, ⟨357, false, (440293/1000000)⟩, ⟨56, false, (256423/500000)⟩, ⟨15, true, (12753/62500)⟩, ⟨28, true, (144089/500000)⟩, ⟨168, true, (226467/1000000)⟩, ⟨468, true, (12941/62500)⟩, ⟨256, true, (148949/1000000)⟩, ⟨379, true, (192019/1000000)⟩, ⟨345, true, (75887/500000)⟩, ⟨37, true, (317947/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨346, true, (104757/500000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨48, false, (620807/1000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 29, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [29, 22, 54, 56, 6, 20, 59], ⟨67, true, (139909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [28, 17, 53, 55, 56, 9], ⟨126, true, (20957/100000)⟩⟩, ⟨.polynomial 1, [22, 60, 5], ⟨35, true, (372333/500000)⟩⟩, ⟨.polynomial 1, [41, 61, 6], ⟨37, false, (424521/1000000)⟩⟩, ⟨.polynomial 40, [65, 3, 51], ⟨37, true, (325909/1000000)⟩⟩, ⟨.polynomial 41, [66, 62, 10], ⟨38, true, (57047/200000)⟩⟩, ⟨.polynomial 3, [65, 64, 8], ⟨45, true, (356891/1000000)⟩⟩, ⟨.polynomial 56, [65, 14, 8], ⟨58, true, (534483/1000000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (534483/1000000)⟩, ⟨45, true, (356891/1000000)⟩, ⟨38, true, (57047/200000)⟩, ⟨37, true, (325909/1000000)⟩, ⟨37, false, (424521/1000000)⟩, ⟨35, true, (372333/500000)⟩, ⟨126, true, (20957/100000)⟩, ⟨67, true, (139909/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 57, [64, 12, 55], ⟨237, true, (297421/1000000)⟩⟩, ⟨.polynomial 43, [7, 61, 24], ⟨128, true, (529037/1000000)⟩⟩, ⟨.polynomial 46, [72, 19, 24, 65, 35], ⟨24, true, (291159/1000000)⟩⟩, ⟨.polynomial 6, [66, 63, 65, 1, 38], ⟨126, true, (104883/500000)⟩⟩, ⟨.polynomial 7, [9, 62, 6, 31, 51], ⟨358, true, (28771/200000)⟩⟩, ⟨.polynomial 47, [23, 0, 7, 62, 51], ⟨138, true, (58477/200000)⟩⟩, ⟨.polynomial 11, [75, 0, 8, 62, 51], ⟨368, true, (100293/1000000)⟩⟩, ⟨.polynomial 58, [76, 33, 75, 62, 11], ⟨369, true, (1941/10000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (1941/10000)⟩, ⟨368, true, (100293/1000000)⟩, ⟨138, true, (58477/200000)⟩, ⟨358, true, (28771/200000)⟩, ⟨126, true, (104883/500000)⟩, ⟨24, true, (291159/1000000)⟩, ⟨128, true, (529037/1000000)⟩, ⟨237, true, (297421/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 59, [5, 62, 9, 25, 48], ⟨245, true, (134789/500000)⟩⟩, ⟨.polynomial 48, [14, 63, 10, 4, 48], ⟨345, true, (77649/500000)⟩⟩, ⟨.polynomial 49, [11, 60, 31, 63, 42], ⟨59, true, (7769/50000)⟩⟩, ⟨.polynomial 14, [1, 61, 68, 64, 43], ⟨359, true, (9187/40000)⟩⟩, ⟨.polynomial 50, [20, 72, 77, 37, 43], ⟨26, true, (108229/1000000)⟩⟩, ⟨.polynomial 17, [16, 74, 79, 12, 32], ⟨27, true, (131661/1000000)⟩⟩, ⟨.polynomial 51, [69, 3, 62, 19, 6, 80, 34], ⟨379, true, (198413/1000000)⟩⟩, ⟨.polynomial 60, [6, 80, 69, 2, 32, 23, 49], ⟨46, true, (252993/1000000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (252993/1000000)⟩, ⟨379, true, (198413/1000000)⟩, ⟨27, true, (131661/1000000)⟩, ⟨26, true, (108229/1000000)⟩, ⟨359, true, (9187/40000)⟩, ⟨59, true, (7769/50000)⟩, ⟨345, true, (77649/500000)⟩, ⟨245, true, (134789/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [34, 78, 72, 13, 85, 79, 53], ⟨16, true, (210611/1000000)⟩⟩, ⟨.polynomial 52, [7, 4, 18, 81, 22, 79, 64], ⟨256, true, (152429/1000000)⟩⟩, ⟨.polynomial 23, [80, 12, 78, 77, 35, 74, 54], ⟨468, true, (4213/20000)⟩⟩, ⟨.polynomial 24, [14, 2, 19, 75, 21, 70, 65], ⟨168, true, (114547/500000)⟩⟩, ⟨.polynomial 61, [10, 85, 21, 13, 25, 1, 67], ⟨568, true, (66179/250000)⟩⟩, ⟨.polynomial 28, [7, 87, 82], ⟨25, true, (317661/1000000)⟩⟩, ⟨.polynomial 29, [9, 87, 82], ⟨28, true, (294229/1000000)⟩⟩, ⟨.polynomial 62, [92, 7, 53], ⟨34, true, (555507/1000000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (555507/1000000)⟩, ⟨28, true, (294229/1000000)⟩, ⟨25, true, (317661/1000000)⟩, ⟨568, true, (66179/250000)⟩, ⟨168, true, (114547/500000)⟩, ⟨468, true, (4213/20000)⟩, ⟨256, true, (152429/1000000)⟩, ⟨16, true, (210611/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [70, 42, 81], ⟨15, true, (43329/200000)⟩⟩, ⟨.polynomial 54, [28, 91, 36], ⟨35, true, (188157/250000)⟩⟩, ⟨.polynomial 54, [72, 29, 92], ⟨357, false, (432331/1000000)⟩⟩, ⟨.polynomial 31, [96, 10, 83], ⟨13, true, (396611/1000000)⟩⟩, ⟨.polynomial 33, [97, 93, 21], ⟨38, true, (286293/1000000)⟩⟩, ⟨.polynomial 35, [91, 89, 10], ⟨248, true, (7933/20000)⟩⟩, ⟨.polynomial 63, [12, 90, 9], ⟨258, true, (102029/200000)⟩⟩, ⟨.polynomial 36, [27, 91, 11], ⟨128, true, (26593/50000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (26593/50000)⟩, ⟨258, true, (102029/200000)⟩, ⟨248, true, (7933/20000)⟩, ⟨38, true, (286293/1000000)⟩, ⟨13, true, (396611/1000000)⟩, ⟨357, false, (432331/1000000)⟩, ⟨35, true, (188157/250000)⟩, ⟨15, true, (43329/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [35, 76], ⟨78, true, (194259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [79, 44, 99, 36, 104, 11], ⟨27, true, (131781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [80, 45, 100, 37, 6, 9], ⟨17, true, (31569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [81, 46, 101, 38, 103, 24], ⟨79, true, (13531/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [81, 92, 19, 105, 12, 95], ⟨346, true, (211791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [82, 93, 20, 106, 11, 94], ⟨356, true, (247683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [83, 94, 21, 107, 9, 32], ⟨368, true, (100477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [43, 94, 46, 108, 40, 29, 49], ⟨456, true, (202877/1000000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (202877/1000000)⟩, ⟨368, true, (100477/1000000)⟩, ⟨356, true, (247683/1000000)⟩, ⟨346, true, (211791/1000000)⟩, ⟨79, true, (13531/100000)⟩, ⟨17, true, (31569/250000)⟩, ⟨27, true, (131781/1000000)⟩, ⟨78, true, (194259/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨456, true, (202877/1000000)⟩, ⟨368, true, (100477/1000000)⟩, ⟨356, true, (247683/1000000)⟩, ⟨346, true, (211791/1000000)⟩, ⟨79, true, (13531/100000)⟩, ⟨17, true, (31569/250000)⟩, ⟨27, true, (131781/1000000)⟩, ⟨78, true, (194259/1000000)⟩, ⟨128, true, (26593/50000)⟩, ⟨258, true, (102029/200000)⟩, ⟨248, true, (7933/20000)⟩, ⟨38, true, (286293/1000000)⟩, ⟨13, true, (396611/1000000)⟩, ⟨357, false, (432331/1000000)⟩, ⟨35, true, (188157/250000)⟩, ⟨15, true, (43329/200000)⟩, ⟨28, true, (294229/1000000)⟩, ⟨25, true, (317661/1000000)⟩, ⟨568, true, (66179/250000)⟩, ⟨168, true, (114547/500000)⟩, ⟨468, true, (4213/20000)⟩, ⟨256, true, (152429/1000000)⟩, ⟨46, true, (252993/1000000)⟩, ⟨379, true, (198413/1000000)⟩, ⟨26, true, (108229/1000000)⟩, ⟨359, true, (9187/40000)⟩, ⟨345, true, (77649/500000)⟩, ⟨358, true, (28771/200000)⟩, ⟨126, true, (104883/500000)⟩, ⟨58, true, (534483/1000000)⟩, ⟨45, true, (356891/1000000)⟩, ⟨37, true, (325909/1000000)⟩, ⟨67, true, (139909/1000000)⟩, ⟨457, true, (170891/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 35, 36, 40, 41, 43, 47, 50, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [45, 33, 69, 70, 11, 61, 27], ⟨378, true, (170761/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 56, 6, 71, 25, 66, 29], ⟨267, true, (112509/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 53, 6, 34, 16, 4, 27], ⟨357, true, (337693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [45, 54, 7, 35, 33, 3, 59], ⟨457, true, (5511/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [46, 55, 8, 36, 33, 22, 38], ⟨578, true, (127687/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 8, 70, 72, 22, 19, 35], ⟨56, true, (391669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 9, 71, 73, 12, 37, 76], ⟨67, true, (71567/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [46, 27, 70, 72, 73, 15], ⟨126, true, (105131/500000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (105131/500000)⟩, ⟨67, true, (71567/500000)⟩, ⟨56, true, (391669/1000000)⟩, ⟨578, true, (127687/500000)⟩, ⟨457, true, (5511/31250)⟩, ⟨357, true, (337693/1000000)⟩, ⟨267, true, (112509/1000000)⟩, ⟨378, true, (170761/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [14, 77, 72], ⟨25, true, (317781/1000000)⟩⟩, ⟨.polynomial 64, [81, 31, 12], ⟨34, true, (69723/125000)⟩⟩, ⟨.polynomial 65, [59, 82, 12], ⟨56, false, (510557/1000000)⟩⟩, ⟨.polynomial 1, [42, 80, 8], ⟨35, true, (378301/500000)⟩⟩, ⟨.polynomial 1, [61, 81, 9], ⟨37, false, (420547/1000000)⟩⟩, ⟨.polynomial 40, [85, 6, 71], ⟨37, true, (164567/500000)⟩⟩, ⟨.polynomial 41, [86, 82, 15], ⟨38, true, (286477/1000000)⟩⟩, ⟨.polynomial 3, [85, 84, 11], ⟨45, true, (22647/62500)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (22647/62500)⟩, ⟨38, true, (286477/1000000)⟩, ⟨37, true, (164567/500000)⟩, ⟨37, false, (420547/1000000)⟩, ⟨35, true, (378301/500000)⟩, ⟨56, false, (510557/1000000)⟩, ⟨34, true, (69723/125000)⟩, ⟨25, true, (317781/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [85, 23, 11], ⟨58, true, (542633/1000000)⟩⟩, ⟨.polynomial 57, [84, 15, 75], ⟨237, true, (298509/1000000)⟩⟩, ⟨.polynomial 43, [10, 81, 37], ⟨128, true, (133089/250000)⟩⟩, ⟨.polynomial 46, [92, 29, 35, 85, 56], ⟨24, true, (296719/1000000)⟩⟩, ⟨.polynomial 6, [86, 83, 85, 1, 59], ⟨126, true, (210349/1000000)⟩⟩, ⟨.polynomial 7, [9, 82, 6, 47, 71], ⟨358, true, (29361/200000)⟩⟩, ⟨.polynomial 8, [12, 81, 94, 84, 70], ⟨346, true, (212187/1000000)⟩⟩, ⟨.polynomial 47, [35, 1, 8, 83, 72], ⟨138, true, (147589/500000)⟩⟩]
def state21 : List Endpoint := [⟨138, true, (147589/500000)⟩, ⟨346, true, (212187/1000000)⟩, ⟨358, true, (29361/200000)⟩, ⟨126, true, (210349/1000000)⟩, ⟨24, true, (296719/1000000)⟩, ⟨128, true, (133089/250000)⟩, ⟨237, true, (298509/1000000)⟩, ⟨58, true, (542633/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨138, true, (147589/500000)⟩, ⟨346, true, (212187/1000000)⟩, ⟨358, true, (29361/200000)⟩, ⟨126, true, (210349/1000000)⟩, ⟨24, true, (296719/1000000)⟩, ⟨237, true, (298509/1000000)⟩, ⟨58, true, (542633/1000000)⟩, ⟨45, true, (22647/62500)⟩, ⟨38, true, (286477/1000000)⟩, ⟨37, true, (164567/500000)⟩, ⟨37, false, (420547/1000000)⟩, ⟨35, true, (378301/500000)⟩, ⟨56, false, (510557/1000000)⟩, ⟨25, true, (317781/1000000)⟩, ⟨67, true, (71567/500000)⟩, ⟨56, true, (391669/1000000)⟩, ⟨457, true, (5511/31250)⟩, ⟨357, true, (337693/1000000)⟩, ⟨378, true, (170761/1000000)⟩, ⟨258, true, (102029/200000)⟩, ⟨248, true, (7933/20000)⟩, ⟨13, true, (396611/1000000)⟩, ⟨357, false, (432331/1000000)⟩, ⟨15, true, (43329/200000)⟩, ⟨256, true, (152429/1000000)⟩, ⟨379, true, (198413/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 33, 34, 36, 37, 39, 45, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [64, 18, 8, 50, 10], ⟨368, true, (101113/1000000)⟩⟩, ⟨.polynomial 58, [65, 26, 64, 51, 11], ⟨369, true, (49337/250000)⟩⟩, ⟨.polynomial 67, [15, 51, 9, 21, 37], ⟨245, true, (138053/500000)⟩⟩, ⟨.polynomial 48, [14, 52, 10, 5, 38], ⟨345, true, (39779/250000)⟩⟩, ⟨.polynomial 49, [11, 49, 27, 52, 32], ⟨59, true, (80191/500000)⟩⟩, ⟨.polynomial 14, [1, 50, 57, 53, 33], ⟨359, true, (57683/250000)⟩⟩, ⟨.polynomial 50, [21, 61, 66, 30, 33], ⟨26, true, (110513/1000000)⟩⟩, ⟨.polynomial 17, [16, 63, 68, 12, 29], ⟨27, true, (67507/500000)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (67507/500000)⟩, ⟨26, true, (110513/1000000)⟩, ⟨359, true, (57683/250000)⟩, ⟨59, true, (80191/500000)⟩, ⟨345, true, (39779/250000)⟩, ⟨245, true, (138053/500000)⟩, ⟨369, true, (49337/250000)⟩, ⟨368, true, (101113/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [58, 3, 51, 19, 6, 69, 20], ⟨379, true, (10149/50000)⟩⟩, ⟨.polynomial 60, [6, 69, 58, 2, 29, 24, 39], ⟨46, true, (26017/100000)⟩⟩, ⟨.polynomial 20, [31, 67, 61, 14, 74, 68, 43], ⟨16, true, (211881/1000000)⟩⟩, ⟨.polynomial 52, [7, 4, 18, 70, 22, 68, 53], ⟨256, true, (155489/1000000)⟩⟩, ⟨.polynomial 23, [69, 12, 67, 66, 32, 63, 44], ⟨468, true, (211647/1000000)⟩⟩, ⟨.polynomial 24, [15, 2, 19, 64, 21, 59, 54], ⟨168, true, (231521/1000000)⟩⟩, ⟨.polynomial 61, [10, 74, 21, 13, 25, 1, 56], ⟨568, true, (67607/250000)⟩⟩, ⟨.polynomial 28, [7, 76, 71], ⟨25, true, (160507/500000)⟩⟩]
def state23 : List Endpoint := [⟨25, true, (160507/500000)⟩, ⟨568, true, (67607/250000)⟩, ⟨168, true, (231521/1000000)⟩, ⟨468, true, (211647/1000000)⟩, ⟨256, true, (155489/1000000)⟩, ⟨16, true, (211881/1000000)⟩, ⟨46, true, (26017/100000)⟩, ⟨379, true, (10149/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [9, 76, 71], ⟨28, true, (296513/1000000)⟩⟩, ⟨.polynomial 62, [81, 7, 18], ⟨34, true, (565357/1000000)⟩⟩, ⟨.polynomial 53, [59, 39, 70], ⟨15, true, (219223/1000000)⟩⟩, ⟨.polynomial 54, [28, 80, 36], ⟨35, true, (759827/1000000)⟩⟩, ⟨.polynomial 54, [61, 29, 81], ⟨357, false, (214553/500000)⟩⟩, ⟨.polynomial 31, [85, 10, 72], ⟨13, true, (397881/1000000)⟩⟩, ⟨.polynomial 33, [86, 82, 21], ⟨38, true, (287113/1000000)⟩⟩, ⟨.polynomial 35, [80, 78, 10], ⟨248, true, (397647/1000000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (397647/1000000)⟩, ⟨38, true, (287113/1000000)⟩, ⟨13, true, (397881/1000000)⟩, ⟨357, false, (214553/500000)⟩, ⟨35, true, (759827/1000000)⟩, ⟨15, true, (219223/1000000)⟩, ⟨34, true, (565357/1000000)⟩, ⟨28, true, (296513/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [12, 79, 9], ⟨258, true, (518917/1000000)⟩⟩, ⟨.polynomial 36, [28, 80, 11], ⟨128, true, (53487/100000)⟩⟩, ⟨.polynomial 55, [35, 65], ⟨78, true, (196181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [68, 44, 88, 36, 5, 8], ⟨17, true, (16029/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [69, 45, 89, 37, 91, 23], ⟨79, true, (137833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 80, 18, 93, 11, 83], ⟨346, true, (106751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [70, 81, 19, 94, 10, 82], ⟨356, true, (248933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [41, 81, 45, 95, 8, 49], ⟨368, true, (50627/500000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (50627/500000)⟩, ⟨356, true, (248933/1000000)⟩, ⟨346, true, (106751/500000)⟩, ⟨79, true, (137833/1000000)⟩, ⟨17, true, (16029/125000)⟩, ⟨78, true, (196181/1000000)⟩, ⟨128, true, (53487/100000)⟩, ⟨258, true, (518917/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [42, 82, 46, 96, 39, 28, 48], ⟨456, true, (207871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [70, 49, 94, 95, 10, 86, 35], ⟨378, true, (86899/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 81, 6, 96, 27, 91, 37], ⟨267, true, (112933/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [69, 78, 6, 49, 15, 4, 29], ⟨357, true, (34011/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [70, 79, 7, 50, 43, 3, 84], ⟨457, true, (179469/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [71, 80, 8, 51, 43, 22, 63], ⟨578, true, (129643/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 8, 95, 97, 22, 18, 45], ⟨56, true, (24747/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [72, 9, 96, 98, 31, 48, 101], ⟨67, true, (144907/1000000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (144907/1000000)⟩, ⟨56, true, (24747/62500)⟩, ⟨578, true, (129643/500000)⟩, ⟨457, true, (179469/1000000)⟩, ⟨357, true, (34011/100000)⟩, ⟨267, true, (112933/1000000)⟩, ⟨378, true, (86899/500000)⟩, ⟨456, true, (207871/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (144907/1000000)⟩, ⟨56, true, (24747/62500)⟩, ⟨578, true, (129643/500000)⟩, ⟨457, true, (179469/1000000)⟩, ⟨357, true, (34011/100000)⟩, ⟨267, true, (112933/1000000)⟩, ⟨378, true, (86899/500000)⟩, ⟨368, true, (50627/500000)⟩, ⟨356, true, (248933/1000000)⟩, ⟨346, true, (106751/500000)⟩, ⟨78, true, (196181/1000000)⟩, ⟨128, true, (53487/100000)⟩, ⟨258, true, (518917/1000000)⟩, ⟨248, true, (397647/1000000)⟩, ⟨13, true, (397881/1000000)⟩, ⟨357, false, (214553/500000)⟩, ⟨15, true, (219223/1000000)⟩, ⟨28, true, (296513/1000000)⟩, ⟨25, true, (160507/500000)⟩, ⟨168, true, (231521/1000000)⟩, ⟨468, true, (211647/1000000)⟩, ⟨256, true, (155489/1000000)⟩, ⟨46, true, (26017/100000)⟩, ⟨379, true, (10149/50000)⟩, ⟨345, true, (39779/250000)⟩, ⟨37, true, (164567/500000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (80642140571/200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 18, 19, 21, 23, 24, 26, 27, 28, 30, 31, 36, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [31, 20, 55, 57, 58, 11], ⟨126, true, (210791/1000000)⟩⟩, ⟨.polynomial 64, [65, 23, 10], ⟨34, true, (35417/62500)⟩⟩, ⟨.polynomial 65, [43, 66, 10], ⟨56, false, (509307/1000000)⟩⟩, ⟨.polynomial 1, [28, 64, 7], ⟨35, true, (190561/250000)⟩⟩, ⟨.polynomial 1, [45, 65, 8], ⟨37, false, (41813/100000)⟩⟩, ⟨.polynomial 40, [69, 5, 55], ⟨37, true, (330907/1000000)⟩⟩, ⟨.polynomial 41, [70, 66, 13], ⟨38, true, (143627/500000)⟩⟩, ⟨.polynomial 3, [69, 68, 10], ⟨45, true, (365469/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (365469/1000000)⟩, ⟨38, true, (143627/500000)⟩, ⟨37, true, (330907/1000000)⟩, ⟨37, false, (41813/100000)⟩, ⟨35, true, (190561/250000)⟩, ⟨56, false, (509307/1000000)⟩, ⟨34, true, (35417/62500)⟩, ⟨126, true, (210791/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [69, 18, 10], ⟨58, true, (548467/1000000)⟩⟩, ⟨.polynomial 57, [68, 14, 59], ⟨237, true, (298933/1000000)⟩⟩, ⟨.polynomial 43, [9, 65, 29], ⟨128, true, (33457/62500)⟩⟩, ⟨.polynomial 46, [76, 24, 28, 69, 40], ⟨24, true, (11951/40000)⟩⟩, ⟨.polynomial 6, [70, 67, 69, 1, 43], ⟨126, true, (210869/1000000)⟩⟩, ⟨.polynomial 7, [9, 66, 6, 37, 55], ⟨358, true, (18629/125000)⟩⟩, ⟨.polynomial 8, [12, 65, 78, 68, 54], ⟨346, true, (21373/100000)⟩⟩, ⟨.polynomial 47, [29, 1, 8, 67, 56], ⟨138, true, (297053/1000000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (297053/1000000)⟩, ⟨346, true, (21373/100000)⟩, ⟨358, true, (18629/125000)⟩, ⟨126, true, (210869/1000000)⟩, ⟨24, true, (11951/40000)⟩, ⟨128, true, (33457/62500)⟩, ⟨237, true, (298933/1000000)⟩, ⟨58, true, (548467/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [80, 22, 9, 66, 11], ⟨368, true, (51273/500000)⟩⟩, ⟨.polynomial 58, [81, 40, 80, 67, 12], ⟨369, true, (39901/200000)⟩⟩, ⟨.polynomial 67, [36, 67, 10, 30, 53], ⟨245, true, (282669/1000000)⟩⟩, ⟨.polynomial 48, [15, 68, 11, 5, 54], ⟨345, true, (161429/1000000)⟩⟩, ⟨.polynomial 49, [12, 65, 36, 68, 48], ⟨59, true, (4049/25000)⟩⟩, ⟨.polynomial 14, [1, 66, 73, 69, 49], ⟨359, true, (231373/1000000)⟩⟩, ⟨.polynomial 50, [23, 77, 82, 43, 49], ⟨26, true, (28001/250000)⟩⟩, ⟨.polynomial 17, [17, 79, 84, 13, 38], ⟨27, true, (27301/200000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (27301/200000)⟩, ⟨26, true, (28001/250000)⟩, ⟨359, true, (231373/1000000)⟩, ⟨59, true, (4049/25000)⟩, ⟨345, true, (161429/1000000)⟩, ⟨245, true, (282669/1000000)⟩, ⟨369, true, (39901/200000)⟩, ⟨368, true, (51273/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [74, 3, 67, 20, 6, 85, 21], ⟨379, true, (20519/100000)⟩⟩, ⟨.polynomial 60, [6, 85, 74, 2, 38, 26, 55], ⟨46, true, (66009/250000)⟩⟩, ⟨.polynomial 20, [40, 83, 77, 14, 90, 84, 59], ⟨16, true, (212401/1000000)⟩⟩, ⟨.polynomial 52, [7, 4, 19, 86, 23, 84, 69], ⟨256, true, (31433/200000)⟩⟩, ⟨.polynomial 23, [85, 12, 83, 82, 41, 79, 60], ⟨468, true, (42419/200000)⟩⟩, ⟨.polynomial 24, [15, 2, 20, 80, 22, 75, 70], ⟨168, true, (58293/250000)⟩⟩, ⟨.polynomial 68, [26, 73, 8, 30, 9, 80, 68], ⟨567, true, (151069/1000000)⟩⟩, ⟨.polynomial 61, [11, 91, 23, 14, 27, 2, 73], ⟨568, true, (136869/500000)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (136869/500000)⟩, ⟨567, true, (151069/1000000)⟩, ⟨168, true, (58293/250000)⟩, ⟨468, true, (42419/200000)⟩, ⟨256, true, (31433/200000)⟩, ⟨16, true, (212401/1000000)⟩, ⟨46, true, (66009/250000)⟩, ⟨379, true, (20519/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨568, true, (136869/500000)⟩, ⟨567, true, (151069/1000000)⟩, ⟨168, true, (58293/250000)⟩, ⟨468, true, (42419/200000)⟩, ⟨256, true, (31433/200000)⟩, ⟨16, true, (212401/1000000)⟩, ⟨46, true, (66009/250000)⟩, ⟨379, true, (20519/100000)⟩, ⟨27, true, (27301/200000)⟩, ⟨26, true, (28001/250000)⟩, ⟨359, true, (231373/1000000)⟩, ⟨59, true, (4049/25000)⟩, ⟨345, true, (161429/1000000)⟩, ⟨368, true, (51273/500000)⟩, ⟨346, true, (21373/100000)⟩, ⟨358, true, (18629/125000)⟩, ⟨126, true, (210869/1000000)⟩, ⟨58, true, (548467/1000000)⟩, ⟨45, true, (365469/1000000)⟩, ⟨37, true, (330907/1000000)⟩, ⟨37, false, (41813/100000)⟩, ⟨67, true, (144907/1000000)⟩, ⟨457, true, (179469/1000000)⟩, ⟨357, true, (34011/100000)⟩, ⟨378, true, (86899/500000)⟩, ⟨13, true, (397881/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 23, 24, 26, 27, 32, 35, 36, 38, 46, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [8, 60, 55], ⟨25, true, (64501/200000)⟩⟩, ⟨.polynomial 29, [10, 60, 55], ⟨28, true, (74501/250000)⟩⟩, ⟨.polynomial 62, [65, 8, 16], ⟨34, true, (285383/500000)⟩⟩, ⟨.polynomial 53, [44, 28, 54], ⟨15, true, (220493/1000000)⟩⟩, ⟨.polynomial 54, [23, 64, 27], ⟨35, true, (764017/1000000)⟩⟩, ⟨.polynomial 54, [46, 24, 65], ⟨357, false, (427333/1000000)⟩⟩, ⟨.polynomial 31, [69, 11, 56], ⟨13, true, (398401/1000000)⟩⟩, ⟨.polynomial 33, [70, 66, 20], ⟨38, true, (144273/500000)⟩⟩]
def state31 : List Endpoint := [⟨38, true, (144273/500000)⟩, ⟨13, true, (398401/1000000)⟩, ⟨357, false, (427333/1000000)⟩, ⟨35, true, (764017/1000000)⟩, ⟨15, true, (220493/1000000)⟩, ⟨34, true, (285383/500000)⟩, ⟨28, true, (74501/250000)⟩, ⟨25, true, (64501/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [64, 62, 11], ⟨248, true, (79619/200000)⟩⟩, ⟨.polynomial 63, [13, 63, 9], ⟨258, true, (523903/1000000)⟩⟩, ⟨.polynomial 36, [26, 64, 12], ⟨128, true, (537041/1000000)⟩⟩, ⟨.polynomial 55, [30, 50], ⟨78, true, (98619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [53, 35, 72, 31, 5, 8], ⟨17, true, (129239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [54, 36, 73, 32, 75, 24], ⟨79, true, (6939/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [55, 37, 74, 33, 10, 65], ⟨157, true, (161717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 65, 20, 78, 12, 68], ⟨346, true, (214441/1000000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (214441/1000000)⟩, ⟨157, true, (161717/1000000)⟩, ⟨79, true, (6939/50000)⟩, ⟨17, true, (129239/1000000)⟩, ⟨78, true, (98619/500000)⟩, ⟨128, true, (537041/1000000)⟩, ⟨258, true, (523903/1000000)⟩, ⟨248, true, (79619/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [56, 66, 21, 79, 11, 67], ⟨356, true, (249661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [37, 66, 38, 80, 9, 41], ⟨368, true, (51417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [38, 67, 39, 81, 36, 30, 40], ⟨456, true, (210823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [56, 41, 79, 80, 11, 71, 34], ⟨378, true, (22/125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 66, 7, 81, 29, 76, 36], ⟨267, true, (11323/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [55, 64, 7, 42, 16, 4, 31], ⟨357, true, (341511/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 65, 8, 43, 40, 3, 69], ⟨457, true, (90589/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 66, 9, 44, 40, 23, 49], ⟨578, true, (130829/500000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (130829/500000)⟩, ⟨457, true, (90589/500000)⟩, ⟨357, true, (341511/1000000)⟩, ⟨267, true, (11323/100000)⟩, ⟨378, true, (22/125)⟩, ⟨456, true, (210823/1000000)⟩, ⟨368, true, (51417/500000)⟩, ⟨356, true, (249661/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 8, 80, 82, 23, 19, 42], ⟨56, true, (199059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 9, 81, 83, 33, 44, 86], ⟨67, true, (72893/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [57, 29, 80, 82, 83, 15], ⟨126, true, (211173/1000000)⟩⟩, ⟨.polynomial 64, [90, 33, 11], ⟨34, true, (571477/1000000)⟩⟩, ⟨.polynomial 65, [69, 91, 11], ⟨56, false, (508579/1000000)⟩⟩, ⟨.polynomial 1, [48, 89, 7], ⟨35, true, (382709/500000)⟩⟩, ⟨.polynomial 1, [71, 90, 8], ⟨37, false, (416729/1000000)⟩⟩, ⟨.polynomial 40, [94, 5, 80], ⟨37, true, (165893/500000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (165893/500000)⟩, ⟨37, false, (416729/1000000)⟩, ⟨35, true, (382709/500000)⟩, ⟨56, false, (508579/1000000)⟩, ⟨34, true, (571477/1000000)⟩, ⟨126, true, (211173/1000000)⟩, ⟨67, true, (72893/500000)⟩, ⟨56, true, (199059/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [95, 91, 14], ⟨38, true, (144417/500000)⟩⟩, ⟨.polynomial 3, [94, 93, 10], ⟨45, true, (183589/500000)⟩⟩, ⟨.polynomial 56, [94, 22, 10], ⟨58, true, (68987/125000)⟩⟩, ⟨.polynomial 57, [93, 14, 84], ⟨237, true, (29923/100000)⟩⟩, ⟨.polynomial 43, [9, 90, 38], ⟨128, true, (107469/200000)⟩⟩, ⟨.polynomial 69, [22, 38, 81], ⟨156, true, (202893/500000)⟩⟩, ⟨.polynomial 46, [102, 29, 36, 95, 67], ⟨24, true, (300093/1000000)⟩⟩, ⟨.polynomial 6, [96, 93, 95, 2, 70], ⟨126, true, (105613/500000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (105613/500000)⟩, ⟨24, true, (300093/1000000)⟩, ⟨156, true, (202893/500000)⟩, ⟨128, true, (107469/200000)⟩, ⟨237, true, (29923/100000)⟩, ⟨58, true, (68987/125000)⟩, ⟨45, true, (183589/500000)⟩, ⟨38, true, (144417/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨126, true, (105613/500000)⟩, ⟨24, true, (300093/1000000)⟩, ⟨156, true, (202893/500000)⟩, ⟨237, true, (29923/100000)⟩, ⟨58, true, (68987/125000)⟩, ⟨45, true, (183589/500000)⟩, ⟨38, true, (144417/500000)⟩, ⟨37, true, (165893/500000)⟩, ⟨37, false, (416729/1000000)⟩, ⟨35, true, (382709/500000)⟩, ⟨56, false, (508579/1000000)⟩, ⟨34, true, (571477/1000000)⟩, ⟨67, true, (72893/500000)⟩, ⟨56, true, (199059/500000)⟩, ⟨457, true, (90589/500000)⟩, ⟨357, true, (341511/1000000)⟩, ⟨378, true, (22/125)⟩, ⟨258, true, (523903/1000000)⟩, ⟨248, true, (79619/200000)⟩, ⟨13, true, (398401/1000000)⟩, ⟨357, false, (427333/1000000)⟩, ⟨15, true, (220493/1000000)⟩, ⟨25, true, (64501/200000)⟩, ⟨256, true, (31433/200000)⟩, ⟨379, true, (20519/100000)⟩, ⟨345, true, (161429/1000000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨39, false, (790886963/1000000000)⟩, ⟨38, false, (5165466639/12500000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 30, 31, 33, 34, 36, 39, 44, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 7, [9, 52, 6, 25, 42], ⟨358, true, (30117/200000)⟩⟩, ⟨.polynomial 8, [12, 51, 64, 54, 41], ⟨346, true, (53641/250000)⟩⟩, ⟨.polynomial 47, [21, 1, 8, 53, 43], ⟨138, true, (149561/500000)⟩⟩, ⟨.polynomial 66, [66, 19, 9, 52, 11], ⟨368, true, (20747/200000)⟩⟩, ⟨.polynomial 58, [67, 28, 66, 53, 12], ⟨369, true, (200669/1000000)⟩⟩, ⟨.polynomial 67, [27, 53, 10, 22, 40], ⟨245, true, (286347/1000000)⟩⟩, ⟨.polynomial 48, [15, 54, 11, 5, 41], ⟨345, true, (162871/1000000)⟩⟩, ⟨.polynomial 49, [12, 52, 28, 54, 35], ⟨59, true, (32557/200000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (32557/200000)⟩, ⟨345, true, (162871/1000000)⟩, ⟨245, true, (286347/1000000)⟩, ⟨369, true, (200669/1000000)⟩, ⟨368, true, (20747/200000)⟩, ⟨138, true, (149561/500000)⟩, ⟨346, true, (53641/250000)⟩, ⟨358, true, (30117/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [1, 53, 59, 55, 36], ⟨359, true, (231773/1000000)⟩⟩, ⟨.polynomial 50, [22, 63, 68, 32, 36], ⟨26, true, (22557/200000)⟩⟩, ⟨.polynomial 17, [17, 65, 70, 13, 30], ⟨27, true, (137327/1000000)⟩⟩, ⟨.polynomial 51, [60, 3, 54, 20, 6, 71, 21], ⟨379, true, (51607/250000)⟩⟩, ⟨.polynomial 60, [6, 71, 60, 2, 30, 25, 42], ⟨46, true, (133007/500000)⟩⟩, ⟨.polynomial 20, [32, 69, 63, 14, 76, 70, 46], ⟨16, true, (212687/1000000)⟩⟩, ⟨.polynomial 52, [7, 4, 19, 72, 23, 70, 56], ⟨256, true, (79057/500000)⟩⟩, ⟨.polynomial 23, [71, 12, 69, 68, 33, 65, 47], ⟨468, true, (26561/125000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (26561/125000)⟩, ⟨256, true, (79057/500000)⟩, ⟨16, true, (212687/1000000)⟩, ⟨46, true, (133007/500000)⟩, ⟨379, true, (51607/250000)⟩, ⟨27, true, (137327/1000000)⟩, ⟨26, true, (22557/200000)⟩, ⟨359, true, (231773/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [15, 2, 20, 66, 22, 18, 57], ⟨168, true, (235607/1000000)⟩⟩, ⟨.polynomial 68, [26, 60, 8, 29, 9, 66, 55], ⟨567, true, (15187/100000)⟩⟩, ⟨.polynomial 61, [11, 77, 23, 14, 27, 2, 60], ⟨568, true, (8623/31250)⟩⟩, ⟨.polynomial 28, [8, 79, 74], ⟨25, true, (323327/1000000)⟩⟩, ⟨.polynomial 29, [10, 79, 74], ⟨28, true, (59757/200000)⟩⟩, ⟨.polynomial 62, [84, 8, 19], ⟨34, true, (286789/500000)⟩⟩, ⟨.polynomial 53, [63, 41, 73], ⟨15, true, (221013/1000000)⟩⟩, ⟨.polynomial 54, [30, 83, 38], ⟨35, true, (766297/1000000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (766297/1000000)⟩, ⟨15, true, (221013/1000000)⟩, ⟨34, true, (286789/500000)⟩, ⟨28, true, (59757/200000)⟩, ⟨25, true, (323327/1000000)⟩, ⟨568, true, (8623/31250)⟩, ⟨567, true, (15187/100000)⟩, ⟨168, true, (235607/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [65, 31, 84], ⟨357, false, (213227/500000)⟩⟩, ⟨.polynomial 31, [88, 11, 75], ⟨13, true, (398687/1000000)⟩⟩, ⟨.polynomial 33, [89, 85, 22], ⟨38, true, (57947/200000)⟩⟩, ⟨.polynomial 35, [83, 81, 11], ⟨248, true, (49811/125000)⟩⟩, ⟨.polynomial 63, [13, 82, 9], ⟨258, true, (10541/20000)⟩⟩, ⟨.polynomial 36, [29, 83, 12], ⟨128, true, (539833/1000000)⟩⟩, ⟨.polynomial 55, [37, 69], ⟨78, true, (98881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [72, 46, 91, 38, 5, 8], ⟨17, true, (129701/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (129701/1000000)⟩, ⟨78, true, (98881/500000)⟩, ⟨128, true, (539833/1000000)⟩, ⟨258, true, (10541/20000)⟩, ⟨248, true, (49811/125000)⟩, ⟨38, true, (57947/200000)⟩, ⟨13, true, (398687/1000000)⟩, ⟨357, false, (213227/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 47, 92, 39, 94, 24], ⟨79, true, (139269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 48, 93, 40, 10, 84], ⟨157, true, (10143/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [74, 84, 20, 97, 12, 87], ⟨346, true, (214929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [75, 85, 21, 98, 11, 86], ⟨356, true, (250057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [44, 85, 48, 99, 9, 52], ⟨368, true, (1624/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [45, 86, 49, 100, 42, 30, 51], ⟨456, true, (212551/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [75, 52, 98, 99, 11, 90, 37], ⟨378, true, (177429/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [75, 85, 7, 100, 29, 95, 39], ⟨267, true, (56699/500000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (56699/500000)⟩, ⟨378, true, (177429/1000000)⟩, ⟨456, true, (212551/1000000)⟩, ⟨368, true, (1624/15625)⟩, ⟨356, true, (250057/1000000)⟩, ⟨346, true, (214929/1000000)⟩, ⟨157, true, (10143/62500)⟩, ⟨79, true, (139269/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨267, true, (56699/500000)⟩, ⟨378, true, (177429/1000000)⟩, ⟨456, true, (212551/1000000)⟩, ⟨368, true, (1624/15625)⟩, ⟨356, true, (250057/1000000)⟩, ⟨346, true, (214929/1000000)⟩, ⟨157, true, (10143/62500)⟩, ⟨79, true, (139269/1000000)⟩, ⟨78, true, (98881/500000)⟩, ⟨128, true, (539833/1000000)⟩, ⟨258, true, (10541/20000)⟩, ⟨248, true, (49811/125000)⟩, ⟨13, true, (398687/1000000)⟩, ⟨357, false, (213227/500000)⟩, ⟨35, true, (766297/1000000)⟩, ⟨15, true, (221013/1000000)⟩, ⟨28, true, (59757/200000)⟩, ⟨25, true, (323327/1000000)⟩, ⟨568, true, (8623/31250)⟩, ⟨567, true, (15187/100000)⟩, ⟨168, true, (235607/1000000)⟩, ⟨468, true, (26561/125000)⟩, ⟨256, true, (79057/500000)⟩, ⟨46, true, (133007/500000)⟩, ⟨379, true, (51607/250000)⟩, ⟨27, true, (137327/1000000)⟩, ⟨359, true, (231773/1000000)⟩, ⟨345, true, (162871/1000000)⟩, ⟨58, true, (68987/125000)⟩, ⟨45, true, (183589/500000)⟩, ⟨37, true, (165893/500000)⟩, ⟨67, true, (72893/500000)⟩, ⟨589, true, (144037/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 44, 45, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 47, 7, 31, 14, 4, 26], ⟨357, true, (342299/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 48, 8, 32, 30, 3, 52], ⟨457, true, (36429/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [42, 49, 9, 33, 30, 20, 34], ⟨578, true, (131557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 8, 63, 65, 20, 17, 32], ⟨56, true, (199653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 9, 64, 66, 29, 34, 69], ⟨67, true, (9141/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [42, 26, 63, 65, 66, 14], ⟨126, true, (211663/1000000)⟩⟩, ⟨.polynomial 64, [73, 29, 11], ⟨34, true, (573943/1000000)⟩⟩, ⟨.polynomial 65, [52, 74, 11], ⟨56, false, (508183/1000000)⟩⟩]
def state41 : List Endpoint := [⟨56, false, (508183/1000000)⟩, ⟨34, true, (573943/1000000)⟩, ⟨126, true, (211663/1000000)⟩, ⟨67, true, (9141/62500)⟩, ⟨56, true, (199653/500000)⟩, ⟨578, true, (131557/500000)⟩, ⟨457, true, (36429/200000)⟩, ⟨357, true, (342299/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 1, [38, 72, 7], ⟨35, true, (153417/200000)⟩⟩, ⟨.polynomial 1, [54, 73, 8], ⟨37, false, (415941/1000000)⟩⟩, ⟨.polynomial 40, [77, 5, 63], ⟨37, true, (10383/31250)⟩⟩, ⟨.polynomial 41, [78, 74, 14], ⟨38, true, (18121/62500)⟩⟩, ⟨.polynomial 3, [77, 76, 10], ⟨45, true, (73629/200000)⟩⟩, ⟨.polynomial 56, [77, 21, 10], ⟨58, true, (138469/250000)⟩⟩, ⟨.polynomial 57, [76, 14, 67], ⟨237, true, (149699/500000)⟩⟩, ⟨.polynomial 43, [9, 73, 35], ⟨128, true, (54027/100000)⟩⟩]
def state42 : List Endpoint := [⟨128, true, (54027/100000)⟩, ⟨237, true, (149699/500000)⟩, ⟨58, true, (138469/250000)⟩, ⟨45, true, (73629/200000)⟩, ⟨38, true, (18121/62500)⟩, ⟨37, true, (10383/31250)⟩, ⟨37, false, (415941/1000000)⟩, ⟨35, true, (153417/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [22, 35, 64], ⟨156, true, (203579/500000)⟩⟩, ⟨.polynomial 46, [85, 28, 33, 78, 52], ⟨24, true, (150401/500000)⟩⟩, ⟨.polynomial 6, [79, 76, 78, 2, 55], ⟨126, true, (10587/50000)⟩⟩, ⟨.polynomial 7, [10, 75, 7, 46, 65], ⟨358, true, (30309/200000)⟩⟩, ⟨.polynomial 8, [13, 74, 87, 77, 64], ⟨346, true, (13437/62500)⟩⟩, ⟨.polynomial 47, [33, 1, 9, 76, 66], ⟨138, true, (150247/500000)⟩⟩, ⟨.polynomial 66, [89, 23, 10, 75, 12], ⟨368, true, (104497/1000000)⟩⟩, ⟨.polynomial 58, [90, 47, 89, 76, 13], ⟨369, true, (100663/500000)⟩⟩]
def state43 : List Endpoint := [⟨369, true, (100663/500000)⟩, ⟨368, true, (104497/1000000)⟩, ⟨138, true, (150247/500000)⟩, ⟨346, true, (13437/62500)⟩, ⟨358, true, (30309/200000)⟩, ⟨126, true, (10587/50000)⟩, ⟨24, true, (150401/500000)⟩, ⟨156, true, (203579/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [41, 76, 11, 34, 65], ⟨245, true, (28859/100000)⟩⟩, ⟨.polynomial 48, [16, 77, 12, 5, 66], ⟨345, true, (163713/1000000)⟩⟩, ⟨.polynomial 49, [13, 75, 41, 77, 60], ⟨59, true, (163197/1000000)⟩⟩, ⟨.polynomial 14, [1, 76, 82, 78, 61], ⟨359, true, (116003/500000)⟩⟩, ⟨.polynomial 50, [24, 86, 91, 50, 61], ⟨26, true, (113219/1000000)⟩⟩, ⟨.polynomial 17, [18, 88, 93, 14, 42], ⟨27, true, (137749/1000000)⟩⟩, ⟨.polynomial 51, [83, 3, 77, 21, 6, 94, 22], ⟨379, true, (207089/1000000)⟩⟩, ⟨.polynomial 60, [6, 94, 83, 2, 42, 27, 67], ⟨46, true, (267209/1000000)⟩⟩]
def state44 : List Endpoint := [⟨46, true, (267209/1000000)⟩, ⟨379, true, (207089/1000000)⟩, ⟨27, true, (137749/1000000)⟩, ⟨26, true, (113219/1000000)⟩, ⟨359, true, (116003/500000)⟩, ⟨59, true, (163197/1000000)⟩, ⟨345, true, (163713/1000000)⟩, ⟨245, true, (28859/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨46, true, (267209/1000000)⟩, ⟨379, true, (207089/1000000)⟩, ⟨27, true, (137749/1000000)⟩, ⟨26, true, (113219/1000000)⟩, ⟨359, true, (116003/500000)⟩, ⟨59, true, (163197/1000000)⟩, ⟨345, true, (163713/1000000)⟩, ⟨368, true, (104497/1000000)⟩, ⟨138, true, (150247/500000)⟩, ⟨346, true, (13437/62500)⟩, ⟨358, true, (30309/200000)⟩, ⟨126, true, (10587/50000)⟩, ⟨24, true, (150401/500000)⟩, ⟨156, true, (203579/500000)⟩, ⟨58, true, (138469/250000)⟩, ⟨45, true, (73629/200000)⟩, ⟨38, true, (18121/62500)⟩, ⟨37, true, (10383/31250)⟩, ⟨37, false, (415941/1000000)⟩, ⟨35, true, (153417/200000)⟩, ⟨67, true, (9141/62500)⟩, ⟨457, true, (36429/200000)⟩, ⟨357, true, (342299/1000000)⟩, ⟨378, true, (177429/1000000)⟩, ⟨248, true, (49811/125000)⟩, ⟨13, true, (398687/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 27, 30, 31, 33, 43, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 20, [25, 52, 46, 12, 59, 53, 32], ⟨16, true, (212843/1000000)⟩⟩, ⟨.polynomial 52, [7, 4, 16, 55, 20, 53, 40], ⟨256, true, (1983/12500)⟩⟩, ⟨.polynomial 23, [54, 10, 52, 51, 26, 48, 33], ⟨468, true, (53191/250000)⟩⟩, ⟨.polynomial 24, [13, 2, 17, 49, 19, 16, 41], ⟨168, true, (59271/250000)⟩⟩, ⟨.polynomial 61, [10, 59, 19, 11, 23, 1, 43], ⟨568, true, (138623/500000)⟩⟩, ⟨.polynomial 28, [7, 61, 56], ⟨25, true, (323749/1000000)⟩⟩, ⟨.polynomial 29, [9, 61, 56], ⟨28, true, (299219/1000000)⟩⟩, ⟨.polynomial 62, [66, 7, 16], ⟨34, true, (575201/1000000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (575201/1000000)⟩, ⟨28, true, (299219/1000000)⟩, ⟨25, true, (323749/1000000)⟩, ⟨568, true, (138623/500000)⟩, ⟨168, true, (59271/250000)⟩, ⟨468, true, (53191/250000)⟩, ⟨256, true, (1983/12500)⟩, ⟨16, true, (212843/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [46, 33, 55], ⟨15, true, (221299/1000000)⟩⟩, ⟨.polynomial 54, [26, 65, 31], ⟨35, true, (153511/200000)⟩⟩, ⟨.polynomial 54, [48, 27, 66], ⟨357, false, (6656/15625)⟩⟩, ⟨.polynomial 31, [70, 10, 57], ⟨13, true, (398843/1000000)⟩⟩, ⟨.polynomial 33, [71, 67, 19], ⟨38, true, (290497/1000000)⟩⟩, ⟨.polynomial 35, [65, 63, 10], ⟨248, true, (99691/250000)⟩⟩, ⟨.polynomial 63, [12, 64, 9], ⟨258, true, (264443/500000)⟩⟩, ⟨.polynomial 36, [26, 65, 11], ⟨128, true, (8466/15625)⟩⟩]
def state46 : List Endpoint := [⟨128, true, (8466/15625)⟩, ⟨258, true, (264443/500000)⟩, ⟨248, true, (99691/250000)⟩, ⟨38, true, (290497/1000000)⟩, ⟨13, true, (398843/1000000)⟩, ⟨357, false, (6656/15625)⟩, ⟨35, true, (153511/200000)⟩, ⟨15, true, (221299/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [54, 38, 72, 33, 4, 7], ⟨17, true, (129951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 39, 73, 34, 75, 22], ⟨79, true, (436/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 64, 17, 77, 10, 67], ⟨346, true, (215211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [56, 65, 18, 78, 9, 66], ⟨356, true, (10011/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [38, 65, 40, 79, 7, 43], ⟨368, true, (104623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 66, 41, 80, 36, 27, 42], ⟨456, true, (213543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [58, 43, 78, 79, 9, 70, 32], ⟨378, true, (17829/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 65, 6, 80, 26, 75, 34], ⟨267, true, (56769/500000)⟩⟩]
def state47 : List Endpoint := [⟨267, true, (56769/500000)⟩, ⟨378, true, (17829/100000)⟩, ⟨456, true, (213543/1000000)⟩, ⟨368, true, (104623/1000000)⟩, ⟨356, true, (10011/40000)⟩, ⟨346, true, (215211/1000000)⟩, ⟨79, true, (436/3125)⟩, ⟨17, true, (129951/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [57, 64, 6, 44, 14, 4, 28], ⟨357, true, (342739/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [58, 65, 7, 45, 40, 3, 68], ⟨457, true, (45673/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 7, 78, 80, 20, 16, 41], ⟨56, true, (399943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 8, 79, 81, 29, 44, 84], ⟨67, true, (73251/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [58, 25, 78, 80, 81, 12], ⟨126, true, (212013/1000000)⟩⟩, ⟨.polynomial 64, [88, 29, 10], ⟨34, true, (28771/50000)⟩⟩, ⟨.polynomial 65, [68, 89, 10], ⟨56, false, (101593/200000)⟩⟩, ⟨.polynomial 1, [48, 87, 6], ⟨35, true, (153599/200000)⟩⟩]
def state48 : List Endpoint := [⟨35, true, (153599/200000)⟩, ⟨56, false, (101593/200000)⟩, ⟨34, true, (28771/50000)⟩, ⟨126, true, (212013/1000000)⟩, ⟨67, true, (73251/500000)⟩, ⟨56, true, (399943/1000000)⟩, ⟨457, true, (45673/250000)⟩, ⟨357, true, (342739/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨35, true, (153599/200000)⟩, ⟨56, false, (101593/200000)⟩, ⟨34, true, (28771/50000)⟩, ⟨126, true, (212013/1000000)⟩, ⟨67, true, (73251/500000)⟩, ⟨56, true, (399943/1000000)⟩, ⟨457, true, (45673/250000)⟩, ⟨357, true, (342739/1000000)⟩, ⟨267, true, (56769/500000)⟩, ⟨378, true, (17829/100000)⟩, ⟨368, true, (104623/1000000)⟩, ⟨258, true, (264443/500000)⟩, ⟨248, true, (99691/250000)⟩, ⟨13, true, (398843/1000000)⟩, ⟨357, false, (6656/15625)⟩, ⟨15, true, (221299/1000000)⟩, ⟨28, true, (299219/1000000)⟩, ⟨25, true, (323749/1000000)⟩, ⟨168, true, (59271/250000)⟩, ⟨256, true, (1983/12500)⟩, ⟨379, true, (207089/1000000)⟩, ⟨345, true, (163713/1000000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨248, false, (529049862979/1000000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 38, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [34, 52, 7], ⟨37, false, (415501/1000000)⟩⟩, ⟨.polynomial 40, [56, 5, 42], ⟨37, true, (166251/500000)⟩⟩, ⟨.polynomial 41, [57, 53, 12], ⟨38, true, (290623/1000000)⟩⟩, ⟨.polynomial 3, [56, 55, 9], ⟨45, true, (92173/250000)⟩⟩, ⟨.polynomial 57, [54, 12, 45], ⟨237, true, (149769/500000)⟩⟩, ⟨.polynomial 43, [8, 51, 23], ⟨128, true, (542097/1000000)⟩⟩, ⟨.polynomial 46, [62, 18, 22, 55, 30], ⟨24, true, (301203/1000000)⟩⟩, ⟨.polynomial 6, [56, 53, 55, 1, 33], ⟨126, true, (212061/1000000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (212061/1000000)⟩, ⟨24, true, (301203/1000000)⟩, ⟨128, true, (542097/1000000)⟩, ⟨237, true, (149769/500000)⟩, ⟨45, true, (92173/250000)⟩, ⟨38, true, (290623/1000000)⟩, ⟨37, true, (166251/500000)⟩, ⟨37, false, (415501/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 7, [8, 52, 5, 29, 43], ⟨358, true, (152109/1000000)⟩⟩, ⟨.polynomial 8, [11, 51, 64, 54, 42], ⟨346, true, (215249/1000000)⟩⟩, ⟨.polynomial 47, [23, 1, 7, 53, 44], ⟨138, true, (30133/100000)⟩⟩, ⟨.polynomial 66, [66, 20, 8, 52, 10], ⟨368, true, (20991/200000)⟩⟩, ⟨.polynomial 58, [67, 32, 66, 53, 11], ⟨369, true, (201687/1000000)⟩⟩, ⟨.polynomial 67, [30, 53, 9, 24, 43], ⟨245, true, (289883/1000000)⟩⟩, ⟨.polynomial 48, [14, 54, 10, 5, 44], ⟨345, true, (164197/1000000)⟩⟩, ⟨.polynomial 49, [11, 52, 30, 54, 38], ⟨59, true, (40857/250000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (40857/250000)⟩, ⟨345, true, (164197/1000000)⟩, ⟨245, true, (289883/1000000)⟩, ⟨369, true, (201687/1000000)⟩, ⟨368, true, (20991/200000)⟩, ⟨138, true, (30133/100000)⟩, ⟨346, true, (215249/1000000)⟩, ⟨358, true, (152109/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 14, [1, 53, 59, 55, 39], ⟨359, true, (11607/50000)⟩⟩, ⟨.polynomial 50, [22, 63, 68, 36, 39], ⟨26, true, (22691/200000)⟩⟩, ⟨.polynomial 17, [16, 65, 70, 13, 32], ⟨27, true, (27597/200000)⟩⟩, ⟨.polynomial 51, [60, 3, 55, 19, 6, 71, 20], ⟨379, true, (207453/1000000)⟩⟩, ⟨.polynomial 60, [6, 71, 60, 2, 32, 25, 45], ⟨46, true, (133949/500000)⟩⟩, ⟨.polynomial 20, [34, 69, 63, 14, 76, 70, 49], ⟨16, true, (21293/100000)⟩⟩, ⟨.polynomial 52, [7, 4, 18, 72, 22, 70, 57], ⟨256, true, (39733/250000)⟩⟩, ⟨.polynomial 23, [71, 12, 69, 68, 35, 65, 50], ⟨468, true, (212937/1000000)⟩⟩]
def state51 : List Endpoint := [⟨468, true, (212937/1000000)⟩, ⟨256, true, (39733/250000)⟩, ⟨16, true, (21293/100000)⟩, ⟨46, true, (133949/500000)⟩, ⟨379, true, (207453/1000000)⟩, ⟨27, true, (27597/200000)⟩, ⟨26, true, (22691/200000)⟩, ⟨359, true, (11607/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [9, 75, 20, 12, 24, 0, 59], ⟨568, true, (27801/100000)⟩⟩, ⟨.polynomial 28, [6, 77, 72], ⟨25, true, (64797/200000)⟩⟩, ⟨.polynomial 29, [8, 77, 72], ⟨28, true, (59891/200000)⟩⟩, ⟨.polynomial 62, [82, 6, 17], ⟨34, true, (576147/1000000)⟩⟩, ⟨.polynomial 53, [62, 41, 71], ⟨15, true, (44291/200000)⟩⟩, ⟨.polynomial 54, [27, 81, 36], ⟨35, true, (768241/1000000)⟩⟩, ⟨.polynomial 54, [64, 28, 82], ⟨357, false, (212869/500000)⟩⟩, ⟨.polynomial 31, [86, 9, 73], ⟨13, true, (39893/100000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (39893/100000)⟩, ⟨357, false, (212869/500000)⟩, ⟨35, true, (768241/1000000)⟩, ⟨15, true, (44291/200000)⟩, ⟨34, true, (576147/1000000)⟩, ⟨28, true, (59891/200000)⟩, ⟨25, true, (64797/200000)⟩, ⟨568, true, (27801/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [87, 83, 20], ⟨38, true, (58191/200000)⟩⟩, ⟨.polynomial 35, [81, 79, 9], ⟨248, true, (398937/1000000)⟩⟩, ⟨.polynomial 63, [11, 80, 9], ⟨258, true, (264971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,1, true⟩, [69, 42, 87, 33, 3, 6], ⟨17, true, (65043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [70, 43, 88, 34, 90, 20], ⟨79, true, (139657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [70, 79, 15, 92, 9, 82], ⟨346, true, (1723/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [71, 80, 16, 93, 8, 81], ⟨356, true, (125197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [38, 80, 43, 94, 6, 48], ⟨368, true, (105029/1000000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (105029/1000000)⟩, ⟨356, true, (125197/500000)⟩, ⟨346, true, (1723/8000)⟩, ⟨79, true, (139657/1000000)⟩, ⟨17, true, (65043/500000)⟩, ⟨258, true, (264971/500000)⟩, ⟨248, true, (398937/1000000)⟩, ⟨38, true, (58191/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨368, true, (105029/1000000)⟩, ⟨356, true, (125197/500000)⟩, ⟨346, true, (1723/8000)⟩, ⟨79, true, (139657/1000000)⟩, ⟨17, true, (65043/500000)⟩, ⟨258, true, (264971/500000)⟩, ⟨248, true, (398937/1000000)⟩, ⟨38, true, (58191/200000)⟩, ⟨13, true, (39893/100000)⟩, ⟨357, false, (212869/500000)⟩, ⟨35, true, (768241/1000000)⟩, ⟨15, true, (44291/200000)⟩, ⟨28, true, (59891/200000)⟩, ⟨25, true, (64797/200000)⟩, ⟨256, true, (39733/250000)⟩, ⟨46, true, (133949/500000)⟩, ⟨379, true, (207453/1000000)⟩, ⟨27, true, (27597/200000)⟩, ⟨26, true, (22691/200000)⟩, ⟨359, true, (11607/50000)⟩, ⟨345, true, (164197/1000000)⟩, ⟨358, true, (152109/1000000)⟩, ⟨126, true, (212061/1000000)⟩, ⟨45, true, (92173/250000)⟩, ⟨37, true, (166251/500000)⟩, ⟨37, false, (415501/1000000)⟩, ⟨67, true, (73251/500000)⟩, ⟨457, true, (45673/250000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨128, false, (156601280431/200000000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨58, false, (97066736689/125000000000)⟩, ⟨14, false, (125843/200000)⟩, ⟨45, false, (24280308741/50000000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 20, 21, 22, 23, 25, 31, 32, 36, 38, 39, 44, 46, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [25, 46, 26, 60, 23, 20, 27], ⟨456, true, (214107/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 28, 58, 59, 8, 50, 22], ⟨378, true, (178793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 45, 6, 60, 20, 55, 24], ⟨267, true, (5681/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 44, 6, 29, 13, 4, 22], ⟨357, true, (171491/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [38, 45, 7, 30, 27, 3, 48], ⟨457, true, (183001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 7, 58, 60, 18, 15, 28], ⟨56, true, (200149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 8, 59, 61, 23, 30, 64], ⟨67, true, (73319/500000)⟩⟩, ⟨.polynomial 64, [67, 22, 9], ⟨34, true, (576273/1000000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (576273/1000000)⟩, ⟨67, true, (73319/500000)⟩, ⟨56, true, (200149/500000)⟩, ⟨457, true, (183001/1000000)⟩, ⟨357, true, (171491/500000)⟩, ⟨267, true, (5681/50000)⟩, ⟨378, true, (178793/1000000)⟩, ⟨456, true, (214107/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 65, [47, 68, 9], ⟨56, false, (253923/500000)⟩⟩, ⟨.polynomial 1, [33, 66, 5], ⟨35, true, (192121/250000)⟩⟩, ⟨.polynomial 1, [49, 67, 6], ⟨37, false, (207629/500000)⟩⟩, ⟨.polynomial 40, [71, 4, 57], ⟨37, true, (166319/500000)⟩⟩, ⟨.polynomial 41, [72, 68, 12], ⟨38, true, (291029/1000000)⟩⟩, ⟨.polynomial 3, [71, 70, 8], ⟨45, true, (369001/1000000)⟩⟩, ⟨.polynomial 57, [69, 11, 60], ⟨237, true, (14981/50000)⟩⟩, ⟨.polynomial 46, [76, 21, 27, 69, 45], ⟨24, true, (18839/62500)⟩⟩]
def state55 : List Endpoint := [⟨24, true, (18839/62500)⟩, ⟨237, true, (14981/50000)⟩, ⟨45, true, (369001/1000000)⟩, ⟨38, true, (291029/1000000)⟩, ⟨37, true, (166319/500000)⟩, ⟨37, false, (207629/500000)⟩, ⟨35, true, (192121/250000)⟩, ⟨56, false, (253923/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [6, 65, 3, 36, 56], ⟨358, true, (9527/62500)⟩⟩, ⟨.polynomial 8, [9, 64, 77, 67, 55], ⟨346, true, (215397/1000000)⟩⟩, ⟨.polynomial 47, [26, 1, 5, 66, 57], ⟨138, true, (150909/500000)⟩⟩, ⟨.polynomial 66, [79, 17, 6, 65, 8], ⟨368, true, (105219/1000000)⟩⟩, ⟨.polynomial 58, [80, 36, 79, 66, 9], ⟨369, true, (100943/500000)⟩⟩, ⟨.polynomial 67, [34, 66, 7, 26, 56], ⟨245, true, (4541/15625)⟩⟩, ⟨.polynomial 48, [12, 67, 8, 5, 57], ⟨345, true, (16447/100000)⟩⟩, ⟨.polynomial 49, [9, 65, 34, 67, 52], ⟨59, true, (40889/250000)⟩⟩]
def state56 : List Endpoint := [⟨59, true, (40889/250000)⟩, ⟨345, true, (16447/100000)⟩, ⟨245, true, (4541/15625)⟩, ⟨369, true, (100943/500000)⟩, ⟨368, true, (105219/1000000)⟩, ⟨138, true, (150909/500000)⟩, ⟨346, true, (215397/1000000)⟩, ⟨358, true, (9527/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨59, true, (40889/250000)⟩, ⟨345, true, (16447/100000)⟩, ⟨245, true, (4541/15625)⟩, ⟨369, true, (100943/500000)⟩, ⟨368, true, (105219/1000000)⟩, ⟨138, true, (150909/500000)⟩, ⟨346, true, (215397/1000000)⟩, ⟨24, true, (18839/62500)⟩, ⟨237, true, (14981/50000)⟩, ⟨45, true, (369001/1000000)⟩, ⟨37, true, (166319/500000)⟩, ⟨37, false, (207629/500000)⟩, ⟨35, true, (192121/250000)⟩, ⟨56, false, (253923/500000)⟩, ⟨67, true, (73319/500000)⟩, ⟨56, true, (200149/500000)⟩, ⟨457, true, (183001/1000000)⟩, ⟨357, true, (171491/500000)⟩, ⟨378, true, (178793/1000000)⟩, ⟨248, true, (398937/1000000)⟩, ⟨13, true, (39893/100000)⟩, ⟨357, false, (212869/500000)⟩, ⟨256, true, (39733/250000)⟩, ⟨568, false, (45787318329/100000000000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨258, false, (367664117819/500000000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨234, false, (74484833619/125000000000)⟩, ⟨69, false, (472802298189/1000000000000)⟩, ⟨13, false, (2678064883/5000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (664261/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 30, 32, 33, 38, 52, 53, 55, 56, 57, 58, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [1, 33, 38, 34, 24], ⟨359, true, (46443/200000)⟩⟩, ⟨.polynomial 50, [16, 42, 47, 23, 24], ⟨26, true, (56793/500000)⟩⟩, ⟨.polynomial 17, [12, 44, 49, 10, 23], ⟨27, true, (138113/1000000)⟩⟩, ⟨.polynomial 51, [39, 3, 35, 15, 6, 50, 16], ⟨379, true, (207651/1000000)⟩⟩, ⟨.polynomial 60, [6, 50, 39, 2, 23, 19, 29], ⟨46, true, (53659/200000)⟩⟩, ⟨.polynomial 20, [25, 48, 42, 12, 55, 49, 32], ⟨16, true, (106489/500000)⟩⟩, ⟨.polynomial 23, [49, 11, 47, 46, 25, 43, 32], ⟨468, true, (2663/12500)⟩⟩, ⟨.polynomial 62, [57, 2, 13], ⟨34, true, (144173/250000)⟩⟩]
def state57 : List Endpoint := [⟨34, true, (144173/250000)⟩, ⟨468, true, (2663/12500)⟩, ⟨16, true, (106489/500000)⟩, ⟨46, true, (53659/200000)⟩, ⟨379, true, (207651/1000000)⟩, ⟨27, true, (138113/1000000)⟩, ⟨26, true, (56793/500000)⟩, ⟨359, true, (46443/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [38, 28, 46], ⟨15, true, (110771/500000)⟩⟩, ⟨.polynomial 54, [19, 56, 26], ⟨35, true, (38431/50000)⟩⟩, ⟨.polynomial 31, [60, 4, 47], ⟨13, true, (199489/500000)⟩⟩, ⟨.polynomial 33, [61, 57, 15], ⟨38, true, (291219/1000000)⟩⟩, ⟨.polynomial 35, [55, 53, 5], ⟨248, true, (1247/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [43, 30, 60, 23, 62, 13], ⟨79, true, (139733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [43, 51, 8, 64, 6, 54], ⟨346, true, (21547/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [44, 52, 9, 65, 5, 53], ⟨356, true, (12523/50000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (12523/50000)⟩, ⟨346, true, (21547/100000)⟩, ⟨79, true, (139733/1000000)⟩, ⟨248, true, (1247/3125)⟩, ⟨38, true, (291219/1000000)⟩, ⟨13, true, (199489/500000)⟩, ⟨35, true, (38431/50000)⟩, ⟨15, true, (110771/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [27, 52, 30, 66, 4, 34], ⟨368, true, (52631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 53, 31, 67, 26, 18, 33], ⟨456, true, (107213/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [46, 50, 4, 32, 8, 2, 17], ⟨357, true, (343117/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 51, 5, 33, 28, 1, 53], ⟨457, true, (7327/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 5, 63, 65, 17, 30, 68], ⟨67, true, (146713/1000000)⟩⟩, ⟨.polynomial 65, [51, 71, 5], ⟨56, false, (25389/50000)⟩⟩, ⟨.polynomial 1, [32, 69, 3], ⟨35, true, (153751/200000)⟩⟩, ⟨.polynomial 1, [53, 70, 4], ⟨37, false, (415123/1000000)⟩⟩]
def state59 : List Endpoint := [⟨37, false, (415123/1000000)⟩, ⟨35, true, (153751/200000)⟩, ⟨56, false, (25389/50000)⟩, ⟨67, true, (146713/1000000)⟩, ⟨457, true, (7327/40000)⟩, ⟨357, true, (343117/1000000)⟩, ⟨456, true, (107213/500000)⟩, ⟨368, true, (52631/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨37, false, (415123/1000000)⟩, ⟨35, true, (153751/200000)⟩, ⟨56, false, (25389/50000)⟩, ⟨67, true, (146713/1000000)⟩, ⟨457, true, (7327/40000)⟩, ⟨368, true, (52631/500000)⟩, ⟨248, true, (1247/3125)⟩, ⟨13, true, (199489/500000)⟩, ⟨15, true, (110771/500000)⟩, ⟨379, true, (207651/1000000)⟩, ⟨345, true, (16447/100000)⟩, ⟨145, false, (335739/1000000)⟩, ⟨123, false, (74484833619/125000000000)⟩, ⟨35, false, (21281/25000)⟩, ⟨34, false, (19558694093/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (84231526151/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (664261/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 7, 11, 13, 15, 20, 25, 48, 50, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 40, [29, 3, 18], ⟨37, true, (332713/1000000)⟩⟩, ⟨.polynomial 41, [30, 26, 6], ⟨38, true, (145631/500000)⟩⟩, ⟨.polynomial 3, [29, 28, 6], ⟨45, true, (14767/40000)⟩⟩, ⟨.polynomial 7, [4, 24, 1, 13, 17], ⟨358, true, (30523/200000)⟩⟩, ⟨.polynomial 47, [11, 0, 2, 24, 17], ⟨138, true, (302097/1000000)⟩⟩, ⟨.polynomial 58, [34, 14, 33, 23, 5], ⟨369, true, (50499/250000)⟩⟩, ⟨.polynomial 49, [3, 22, 14, 23, 17], ⟨59, true, (163629/1000000)⟩⟩, ⟨.polynomial 51, [25, 0, 22, 8, 1, 33, 9], ⟨379, true, (207761/1000000)⟩⟩]
def state60 : List Endpoint := [⟨379, true, (207761/1000000)⟩, ⟨59, true, (163629/1000000)⟩, ⟨369, true, (50499/250000)⟩, ⟨138, true, (302097/1000000)⟩, ⟨358, true, (30523/200000)⟩, ⟨45, true, (14767/40000)⟩, ⟨38, true, (145631/500000)⟩, ⟨37, true, (332713/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 23, [32, 3, 31, 30, 14, 27, 20], ⟨468, true, (2131/10000)⟩⟩, ⟨.polynomial 35, [33, 32, 0], ⟨248, true, (3991/10000)⟩⟩]
def state61 : List Endpoint := [⟨248, true, (3991/10000)⟩, ⟨468, true, (2131/10000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-332713/1000000),[])]
def factor7 : Polynomial := [((25233/40000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-3991/10000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-207761/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[0]), ((-217881/1000000),[])]
def factor18 : Polynomial := [(1,[1]), ((-147803/1000000),[])]
def factor19 : Polynomial := [(-1,[0]), ((411843/1000000),[])]
def factor20 : Polynomial := [(-1,[2]), ((21281/25000),[])]
def factor21 : Polynomial := [(1,[3]), ((-664261/1000000),[])]
def factor22 : Polynomial := [(1,[4]), ((-664261/1000000),[])]
def factor23 : Polynomial := [(-1,[5]), ((105887/125000),[])]
def factor24 : Polynomial := [(1,[7]), ((-17437/100000),[])]
def factor25 : Polynomial := [(1,[6]), ((-430741/1000000),[])]
def factor26 : Polynomial := [(-1,[11]), ((413481/1000000),[])]
def factor27 : Polynomial := [(-1,[10]), (1,[])]
def factor28 : Polynomial := [(1,[11]), ((-226289/1000000),[])]
def factor29 : Polynomial := [(1,[2]), ((-181747/250000),[])]
def factor30 : Polynomial := [(-1,[13]), (1,[])]
def factor31 : Polynomial := [(-1,[3]), ((105887/125000),[])]
def factor32 : Polynomial := [(-1,[4]), ((21281/25000),[])]
def factor33 : Polynomial := [(-1,[8]), ((231109/500000),[])]
def factor34 : Polynomial := [(1,[9]), ((-120237/250000),[])]
def factor35 : Polynomial := [(1,[12]), ((-243017/1000000),[])]
def factor36 : Polynomial := [(-1,[9]), ((683169/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36], [(3,[17, 18]), (99,[19, 20]), (52,[18, 21]), (28,[19, 22]), (3,[18, 23]), (48,[18, 24]), (9,[19, 25]), (100,[18, 26]), (87,[17, 27]), (55,[20, 24]), (15,[20, 28]), (3,[29, 30]), (21,[31, 32]), (25,[31, 25]), (4,[31, 33]), (13,[21, 27]), (15,[32, 23]), (7,[22, 34]), (15,[23, 35]), (1,[25, 34]), (1,[24, 33]), (1,[25, 30]), (1,[24, 35]), (4,[33, 30]), (4,[36, 35]), (15,[0]), (15,[1]), (15,[2, 21]), (41,[2, 23]), (7,[3]), (3,[4]), (96,[5]), (3,[6]), (21,[7]), (4,[8]), (7,[9]), (87,[10]), (40,[11]), (13,[12]), (87,[13]), (41,[14]), (3,[15]), (1,[16])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (332713/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((332713/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (14767/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((14767/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (3991/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((3991/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := hb (⟨379, true, (207761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((207761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (217881/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (147803/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (411843/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (21281/25000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (664261/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (664261/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (105887/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (17437/100000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (430741/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (413481/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
  · have hbnd := (hbox 11).1
    have h' : (226289/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (181747/250000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (105887/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (21281/25000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (231109/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (120237/250000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (243017/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (683169/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact weighted_false p hbox hs hstate61


end Stage2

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmpmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmppmpm
