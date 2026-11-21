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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmmpmm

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

def facts : List SFact := [Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-132066791537/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-96699501599/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1656839961/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-612242413/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((16066079267/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7586504693/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16749648283/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((86348334963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-19937/50000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-56057442237/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-69440973363/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43252550213/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-66202604677/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-1519348713/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3783268279/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((18331911689/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨145, false, (128299/500000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨289, false, (87489/100000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨256, false, (24044264199/62500000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨245, false, (51906311327/125000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨238, false, (357142637949/1000000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨56, false, (72104434011/125000000000)⟩, ⟨15, false, (39474864989/62500000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨23, false, (293955122261/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (95112105997/1000000000000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨129, true, (11110806413/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨249, true, (497782154049/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (371701/500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (28616457483/100000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨39, true, (204680497837/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (371701/500000)⟩, ⟨34, true, (347/500)⟩, ⟨29, true, (11110806413/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (128299/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((128299/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (849671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((849671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (427658206299/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((427658206299/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (128299/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((128299/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (87489/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((87489/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (91338192773/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((91338192773/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (24044264199/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((24044264199/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (86891945489/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((86891945489/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (51906311327/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((51906311327/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (724561/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((724561/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (357142637949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((357142637949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (78947441999/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((78947441999/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (724561/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((724561/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (615638469431/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((615638469431/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (72104434011/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((72104434011/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (39474864989/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((39474864989/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (39474864989/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39474864989/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (849671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((849671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (78292943387/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((78292943387/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (293955122261/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((293955122261/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (95112105997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-95112105997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (72341793701/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-72341793701/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (371701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-371701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (436597058727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-436597058727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (371701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-371701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (150329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-150329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (11110806413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-11110806413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (73093688673/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-73093688673/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (497782154049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-497782154049/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (371701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-371701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (28616457483/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-28616457483/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (21707056613/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-21707056613/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (204680497837/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-204680497837/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (371701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-371701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,9) true (11110806413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11110806413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(1,[23, 345]), (-1,[34, 235]), (1,[35, 234])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(1,[235, 456]), (-1,[245, 356]), (-1,[256, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (1,[256, 457]), (-1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [[(1,[256, 579]), (-1,[257, 569]), (-1,[259, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(-1,[236, 567]), (-1,[256, 367]), (1,[267, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(1,[27, 347]), (-1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (-1,[369, 25]), (1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 3 4 5 8
def clause : Clause := [[(1,[345, 278]), (-1,[458, 237]), (-1,[358, 247]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 0 3 4 7
def clause : Clause := [[(-1,[34, 567]), (1,[347, 56]), (-1,[47, 356]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 9
def clause : Clause := [[(-1,[345, 679]), (-1,[459, 367]), (1,[359, 467]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (-1,[679, 45]), (1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 5 0 2 4 1
def clause : Clause := [[(-1,[24, 135]), (1,[124, 35]), (-1,[14, 235]), (-1,[12, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 6 0 2 4 7
def clause : Clause := [[(-1,[24, 367]), (-1,[247, 36]), (-1,[47, 236]), (1,[27, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(-1,[36, 467]), (-1,[46, 367]), (1,[67, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,1,6,9⟩
def clause : Clause := [[(-1,[15, 569]), (-1,[56, 159]), (1,[59, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,2,6,9⟩
def clause : Clause := [[(-1,[25, 569]), (1,[56, 259]), (-1,[59, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 0) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 31], ⟨467, false, (4577/25000)⟩⟩, ⟨.polynomial 1, [19, 57, 53], ⟨347, false, (41093/100000)⟩⟩, ⟨.polynomial 2, [14, 49, 43], ⟨356, false, (352561/1000000)⟩⟩, ⟨.polynomial 3, [47, 43, 30], ⟨245, true, (35139/125000)⟩⟩, ⟨.polynomial 4, [62, 56, 60, 57, 22], ⟨57, true, (82829/500000)⟩⟩, ⟨.polynomial 5, [67, 47, 66, 1, 12], ⟨25, true, (217843/1000000)⟩⟩, ⟨.polynomial 6, [65, 54, 25, 9, 23], ⟨234, true, (119519/250000)⟩⟩, ⟨.polynomial 7, [65, 43, 62, 45, 25], ⟨358, true, (227/1600)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (227/1600)⟩, ⟨234, true, (119519/250000)⟩, ⟨25, true, (217843/1000000)⟩, ⟨57, true, (82829/500000)⟩, ⟨245, true, (35139/125000)⟩, ⟨356, false, (352561/1000000)⟩, ⟨347, false, (41093/100000)⟩, ⟨467, false, (4577/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 41, 65, 45, 24], ⟨346, true, (211651/1000000)⟩⟩, ⟨.polynomial 9, [67, 42, 66, 43, 6], ⟨13, true, (78439/200000)⟩⟩, ⟨.polynomial 9, [68, 43, 67, 44, 26], ⟨356, true, (8757/40000)⟩⟩, ⟨.polynomial 10, [5, 0, 69, 52, 23], ⟨56, true, (14083/40000)⟩⟩, ⟨.polynomial 11, [8, 1, 53, 50, 24], ⟨456, true, (142823/1000000)⟩⟩, ⟨.polynomial 12, [61, 36, 53, 2, 19], ⟨357, true, (220691/1000000)⟩⟩, ⟨.polynomial 13, [10, 38, 56, 39, 14], ⟨259, true, (156909/500000)⟩⟩, ⟨.polynomial 14, [11, 38, 55, 2, 21], ⟨457, true, (51241/500000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (51241/500000)⟩, ⟨259, true, (156909/500000)⟩, ⟨357, true, (220691/1000000)⟩, ⟨456, true, (142823/1000000)⟩, ⟨56, true, (14083/40000)⟩, ⟨356, true, (8757/40000)⟩, ⟨13, true, (78439/200000)⟩, ⟨346, true, (211651/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 38, 1, 39, 22], ⟨579, true, (35827/250000)⟩⟩, ⟨.polynomial 16, [74, 40, 5, 48, 14], ⟨67, true, (117403/1000000)⟩⟩, ⟨.polynomial 17, [65, 41, 59, 49, 15], ⟨267, true, (98127/1000000)⟩⟩, ⟨.polynomial 18, [75, 63, 71, 65, 17], ⟨27, true, (31571/250000)⟩⟩, ⟨.polynomial 19, [10, 61, 53, 14, 77, 62, 32], ⟨16, true, (127017/500000)⟩⟩, ⟨.polynomial 20, [78, 6, 50, 15, 75, 62, 33], ⟨69, true, (225869/1000000)⟩⟩, ⟨.polynomial 21, [48, 68, 14, 66, 58, 62, 25], ⟨278, true, (93123/500000)⟩⟩, ⟨.polynomial 22, [82, 46, 75, 12, 79, 10, 37], ⟨347, true, (43253/200000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (43253/200000)⟩, ⟨278, true, (93123/500000)⟩, ⟨69, true, (225869/1000000)⟩, ⟨16, true, (127017/500000)⟩, ⟨27, true, (31571/250000)⟩, ⟨267, true, (98127/1000000)⟩, ⟨67, true, (117403/1000000)⟩, ⟨579, true, (35827/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 47, 62, 6, 77, 55, 41], ⟨467, true, (30123/250000)⟩⟩, ⟨.polynomial 24, [63, 46, 50, 56, 60, 48, 24], ⟨359, true, (69077/200000)⟩⟩, ⟨.polynomial 25, [45, 43, 74], ⟨25, false, (449627/1000000)⟩⟩, ⟨.polynomial 26, [7, 79, 71], ⟨24, true, (78071/250000)⟩⟩, ⟨.polynomial 27, [45, 18, 62], ⟨15, true, (142963/500000)⟩⟩, ⟨.polynomial 28, [46, 86, 18], ⟨56, false, (268873/500000)⟩⟩, ⟨.polynomial 29, [87, 9, 63], ⟨13, true, (220017/500000)⟩⟩, ⟨.polynomial 30, [88, 13, 62], ⟨37, true, (303403/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (303403/1000000)⟩, ⟨13, true, (220017/500000)⟩, ⟨56, false, (268873/500000)⟩, ⟨15, true, (142963/500000)⟩, ⟨24, true, (78071/250000)⟩, ⟨25, false, (449627/1000000)⟩, ⟨359, true, (69077/200000)⟩, ⟨467, true, (30123/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [89, 10, 61], ⟨39, true, (411869/1000000)⟩⟩, ⟨.polynomial 32, [28, 15, 56], ⟨56, true, (376061/1000000)⟩⟩, ⟨.polynomial 33, [81, 15, 65], ⟨237, true, (284127/1000000)⟩⟩, ⟨.polynomial 34, [79, 75, 19], ⟨245, true, (144241/500000)⟩⟩, ⟨.polynomial 35, [76, 17, 59], ⟨256, true, (284127/1000000)⟩⟩, ⟨.polynomial 36, [60, 20, 58], ⟨569, true, (82327/250000)⟩⟩, ⟨.polynomial 37, [23, 11], ⟨59, true, (175889/1000000)⟩⟩, ⟨.polynomial 38, [32], ⟨123, true, (119519/250000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (119519/250000)⟩, ⟨59, true, (175889/1000000)⟩, ⟨569, true, (82327/250000)⟩, ⟨256, true, (284127/1000000)⟩, ⟨245, true, (144241/500000)⟩, ⟨237, true, (284127/1000000)⟩, ⟨56, true, (376061/1000000)⟩, ⟨39, true, (411869/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,2, false⟩, [58, 16, 92, 8, 103, 12], ⟨27, true, (4127/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [59, 17, 93, 9, 99, 94], ⟨57, true, (21553/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [59, 31, 8, 99, 60, 95], ⟨46, false, (471747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [60, 32, 9, 100, 106, 91], ⟨236, true, (99923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [60, 77, 23, 101, 59, 45], ⟨156, false, (692451/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [2, 20, 27, 97, 6, 70, 7], ⟨579, true, (40189/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [16, 69, 28, 4, 105, 84, 37], ⟨347, true, (16501/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 36, 10, 3, 108, 16, 18], ⟨16, true, (25569/100000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (25569/100000)⟩, ⟨347, true, (16501/62500)⟩, ⟨579, true, (40189/250000)⟩, ⟨156, false, (692451/1000000)⟩, ⟨236, true, (99923/1000000)⟩, ⟨46, false, (471747/1000000)⟩, ⟨57, true, (21553/125000)⟩, ⟨27, true, (4127/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨16, true, (25569/100000)⟩, ⟨347, true, (16501/62500)⟩, ⟨579, true, (40189/250000)⟩, ⟨156, false, (692451/1000000)⟩, ⟨236, true, (99923/1000000)⟩, ⟨46, false, (471747/1000000)⟩, ⟨57, true, (21553/125000)⟩, ⟨27, true, (4127/31250)⟩, ⟨123, true, (119519/250000)⟩, ⟨59, true, (175889/1000000)⟩, ⟨256, true, (284127/1000000)⟩, ⟨245, true, (144241/500000)⟩, ⟨237, true, (284127/1000000)⟩, ⟨39, true, (411869/1000000)⟩, ⟨15, true, (142963/500000)⟩, ⟨359, true, (69077/200000)⟩, ⟨467, true, (30123/250000)⟩, ⟨278, true, (93123/500000)⟩, ⟨67, true, (117403/1000000)⟩, ⟨259, true, (156909/500000)⟩, ⟨357, true, (220691/1000000)⟩, ⟨356, true, (8757/40000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨289, false, (87489/100000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨256, false, (24044264199/62500000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨245, false, (51906311327/125000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨238, false, (357142637949/1000000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨15, false, (39474864989/62500000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨23, false, (293955122261/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨129, true, (11110806413/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨249, true, (497782154049/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (371701/500000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨49, true, (28616457483/100000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (371701/500000)⟩, ⟨29, true, (11110806413/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 19, 22, 23, 25, 30, 33, 34, 37, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 103, 105, 106, 108, 109, 111] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [33, 21, 10, 4, 72, 13, 9], ⟨69, true, (237981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [34, 22, 11, 5, 9, 60], ⟨126, true, (268113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,4, true⟩, [35, 23, 12, 6, 36, 26], ⟨346, false, (32471/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [36, 24, 13, 7, 36], ⟨356, false, (340511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [37, 24, 62, 16, 15, 60], ⟨457, true, (53581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [37, 56, 3, 9, 68, 57], ⟨356, true, (43961/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,9, true⟩, [35, 1, 64, 67, 66, 25], ⟨279, true, (90883/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [32, 47, 0, 24, 18, 52, 51], ⟨457, true, (113779/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (113779/1000000)⟩, ⟨279, true, (90883/500000)⟩, ⟨356, true, (43961/200000)⟩, ⟨457, true, (53581/500000)⟩, ⟨356, false, (340511/1000000)⟩, ⟨346, false, (32471/100000)⟩, ⟨126, true, (268113/1000000)⟩, ⟨69, true, (237981/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [57, 24], ⟨34, true, (360171/500000)⟩⟩, ⟨.polynomial 39, [16, 76, 70], ⟨24, true, (19879/62500)⟩⟩, ⟨.polynomial 40, [80, 10, 61], ⟨13, true, (44169/100000)⟩⟩, ⟨.polynomial 41, [81, 10, 58], ⟨39, true, (423981/1000000)⟩⟩, ⟨.polynomial 42, [18, 30, 54], ⟨56, true, (382827/1000000)⟩⟩, ⟨.polynomial 3, [74, 71, 5], ⟨245, true, (299779/1000000)⟩⟩, ⟨.polynomial 43, [56, 16, 55], ⟨569, true, (86689/250000)⟩⟩, ⟨.polynomial 5, [5, 74, 88, 1, 43], ⟨25, true, (24613/100000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (24613/100000)⟩, ⟨569, true, (86689/250000)⟩, ⟨245, true, (299779/1000000)⟩, ⟨56, true, (382827/1000000)⟩, ⟨39, true, (423981/1000000)⟩, ⟨13, true, (44169/100000)⟩, ⟨24, true, (19879/62500)⟩, ⟨34, true, (360171/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [7, 79, 55, 40, 53], ⟨234, true, (62449/125000)⟩⟩, ⟨.polynomial 44, [91, 11, 87, 80, 54], ⟨236, true, (100019/1000000)⟩⟩, ⟨.polynomial 8, [9, 69, 88, 73, 54], ⟨346, true, (215529/1000000)⟩⟩, ⟨.polynomial 45, [82, 70, 1, 71, 51], ⟨356, true, (109959/500000)⟩⟩, ⟨.polynomial 46, [91, 63, 34, 35, 42], ⟨59, true, (39519/200000)⟩⟩, ⟨.polynomial 47, [80, 6, 31, 64, 24], ⟨259, true, (165491/500000)⟩⟩, ⟨.polynomial 48, [11, 65, 87, 74, 57], ⟨139, true, (174499/1000000)⟩⟩, ⟨.polynomial 49, [78, 66, 0, 69, 45], ⟨149, true, (55541/500000)⟩⟩]
def state8 : List Endpoint := [⟨149, true, (55541/500000)⟩, ⟨139, true, (174499/1000000)⟩, ⟨259, true, (165491/500000)⟩, ⟨59, true, (39519/200000)⟩, ⟨356, true, (109959/500000)⟩, ⟨346, true, (215529/1000000)⟩, ⟨236, true, (100019/1000000)⟩, ⟨234, true, (62449/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [94, 66, 11, 73, 20], ⟨67, true, (129957/1000000)⟩⟩, ⟨.polynomial 17, [7, 67, 35, 74, 21], ⟨267, true, (104917/1000000)⟩⟩, ⟨.polynomial 50, [36, 14, 11, 100, 4, 96, 63], ⟨269, true, (107979/500000)⟩⟩, ⟨.polynomial 51, [7, 94, 69, 18, 76, 95, 32], ⟨357, true, (45631/200000)⟩⟩, ⟨.polynomial 52, [70, 94, 69, 96, 13, 95, 33], ⟨579, true, (83783/500000)⟩⟩, ⟨.polynomial 19, [18, 39, 80, 13, 99, 88, 62], ⟨16, true, (279849/1000000)⟩⟩, ⟨.polynomial 20, [100, 8, 77, 14, 18, 40, 63], ⟨69, true, (60083/250000)⟩⟩, ⟨.polynomial 53, [82, 89, 80, 90, 81, 41, 64], ⟨167, true, (6173/50000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (6173/50000)⟩, ⟨69, true, (60083/250000)⟩, ⟨16, true, (279849/1000000)⟩, ⟨579, true, (83783/500000)⟩, ⟨357, true, (45631/200000)⟩, ⟨269, true, (107979/500000)⟩, ⟨267, true, (104917/1000000)⟩, ⟨67, true, (129957/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (6173/50000)⟩, ⟨69, true, (60083/250000)⟩, ⟨16, true, (279849/1000000)⟩, ⟨579, true, (83783/500000)⟩, ⟨357, true, (45631/200000)⟩, ⟨269, true, (107979/500000)⟩, ⟨267, true, (104917/1000000)⟩, ⟨67, true, (129957/1000000)⟩, ⟨149, true, (55541/500000)⟩, ⟨259, true, (165491/500000)⟩, ⟨59, true, (39519/200000)⟩, ⟨356, true, (109959/500000)⟩, ⟨346, true, (215529/1000000)⟩, ⟨236, true, (100019/1000000)⟩, ⟨234, true, (62449/125000)⟩, ⟨245, true, (299779/1000000)⟩, ⟨13, true, (44169/100000)⟩, ⟨24, true, (19879/62500)⟩, ⟨34, true, (360171/500000)⟩, ⟨457, true, (113779/1000000)⟩, ⟨346, false, (32471/100000)⟩, ⟨347, true, (16501/62500)⟩, ⟨156, false, (692451/1000000)⟩, ⟨57, true, (21553/125000)⟩, ⟨15, true, (142963/500000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨289, false, (87489/100000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨256, false, (24044264199/62500000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨238, false, (357142637949/1000000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨15, false, (39474864989/62500000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨23, false, (293955122261/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨129, true, (11110806413/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨249, true, (497782154049/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (371701/500000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (371701/500000)⟩, ⟨29, true, (11110806413/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 21, 22, 23, 24, 29, 33, 35, 38, 46, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [31, 39, 17, 53, 73, 57, 64], ⟨14, false, (702977/1000000)⟩⟩, ⟨.polynomial 55, [18, 51, 63, 71, 68, 14, 21], ⟨27, true, (73189/500000)⟩⟩, ⟨.polynomial 56, [10, 15, 60, 14, 63, 54, 33], ⟨369, true, (93623/1000000)⟩⟩, ⟨.polynomial 57, [56, 70, 27, 24, 19, 22, 42], ⟨147, true, (229359/1000000)⟩⟩, ⟨.polynomial 23, [22, 48, 61, 11, 72, 54, 43], ⟨467, true, (31399/250000)⟩⟩, ⟨.polynomial 26, [3, 72, 67], ⟨24, true, (166189/500000)⟩⟩, ⟨.polynomial 27, [45, 22, 59], ⟨15, true, (335421/1000000)⟩⟩, ⟨.polynomial 28, [46, 77, 18], ⟨56, false, (536753/1000000)⟩⟩]
def state10 : List Endpoint := [⟨56, false, (536753/1000000)⟩, ⟨15, true, (335421/1000000)⟩, ⟨24, true, (166189/500000)⟩, ⟨467, true, (31399/250000)⟩, ⟨147, true, (229359/1000000)⟩, ⟨369, true, (93623/1000000)⟩, ⟨27, true, (73189/500000)⟩, ⟨14, false, (702977/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [78, 10, 60], ⟨13, true, (465849/1000000)⟩⟩, ⟨.polynomial 30, [79, 16, 59], ⟨37, true, (315957/1000000)⟩⟩, ⟨.polynomial 31, [80, 11, 7], ⟨39, true, (85391/200000)⟩⟩, ⟨.polynomial 58, [78, 18, 6], ⟨46, true, (348553/1000000)⟩⟩, ⟨.polynomial 32, [35, 19, 56], ⟨56, true, (395381/1000000)⟩⟩, ⟨.polynomial 33, [26, 19, 63], ⟨237, true, (18621/62500)⟩⟩, ⟨.polynomial 59, [27, 19, 11], ⟨239, true, (256/625)⟩⟩, ⟨.polynomial 35, [74, 21, 59], ⟨256, true, (290917/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (290917/1000000)⟩, ⟨239, true, (256/625)⟩, ⟨237, true, (18621/62500)⟩, ⟨56, true, (395381/1000000)⟩, ⟨46, true, (348553/1000000)⟩, ⟨39, true, (85391/200000)⟩, ⟨37, true, (315957/1000000)⟩, ⟨13, true, (465849/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [60, 19, 59], ⟨569, true, (176783/500000)⟩⟩, ⟨.polynomial 60, [3, 50], ⟨278, true, (96961/500000)⟩⟩, ⟨.polynomial 38, [32], ⟨123, true, (62449/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [59, 40, 86, 9, 90, 87], ⟨57, true, (35181/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [59, 31, 7, 90, 60, 88], ⟨46, false, (29427/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [60, 32, 8, 91, 95, 85], ⟨236, true, (1563/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [61, 33, 9, 92, 21, 48, 70], ⟨146, false, (706433/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [2, 18, 30, 90, 92, 78, 72], ⟨378, true, (17827/125000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (17827/125000)⟩, ⟨146, false, (706433/1000000)⟩, ⟨236, true, (1563/15625)⟩, ⟨46, false, (29427/62500)⟩, ⟨57, true, (35181/200000)⟩, ⟨123, true, (62449/125000)⟩, ⟨278, true, (96961/500000)⟩, ⟨569, true, (176783/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [16, 68, 31, 4, 42, 81, 36], ⟨347, true, (270459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [60, 36, 9, 3, 97, 14, 35], ⟨69, true, (249863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [61, 37, 10, 4, 7, 86], ⟨126, true, (281319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,4, true⟩, [62, 38, 11, 5, 63, 54], ⟨346, false, (318887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [63, 39, 12, 6, 63], ⟨356, false, (83403/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [64, 33, 88, 15, 102, 20, 22], ⟨17, true, (120269/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [65, 34, 89, 16, 15, 39], ⟨279, true, (188671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [65, 83, 4, 9, 95, 84], ⟨356, true, (109967/500000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (109967/500000)⟩, ⟨279, true, (188671/1000000)⟩, ⟨17, true, (120269/500000)⟩, ⟨356, false, (83403/250000)⟩, ⟨346, false, (318887/1000000)⟩, ⟨126, true, (281319/1000000)⟩, ⟨69, true, (249863/1000000)⟩, ⟨347, true, (270459/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨356, true, (109967/500000)⟩, ⟨279, true, (188671/1000000)⟩, ⟨17, true, (120269/500000)⟩, ⟨356, false, (83403/250000)⟩, ⟨346, false, (318887/1000000)⟩, ⟨69, true, (249863/1000000)⟩, ⟨347, true, (270459/1000000)⟩, ⟨378, true, (17827/125000)⟩, ⟨146, false, (706433/1000000)⟩, ⟨46, false, (29427/62500)⟩, ⟨278, true, (96961/500000)⟩, ⟨569, true, (176783/500000)⟩, ⟨256, true, (290917/1000000)⟩, ⟨46, true, (348553/1000000)⟩, ⟨37, true, (315957/1000000)⟩, ⟨13, true, (465849/1000000)⟩, ⟨15, true, (335421/1000000)⟩, ⟨24, true, (166189/500000)⟩, ⟨467, true, (31399/250000)⟩, ⟨147, true, (229359/1000000)⟩, ⟨369, true, (93623/1000000)⟩, ⟨14, false, (702977/1000000)⟩, ⟨167, true, (6173/50000)⟩, ⟨149, true, (55541/500000)⟩, ⟨245, true, (299779/1000000)⟩, ⟨156, false, (692451/1000000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨289, false, (87489/100000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨256, false, (24044264199/62500000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨238, false, (357142637949/1000000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨15, false, (39474864989/62500000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨23, false, (293955122261/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨249, true, (497782154049/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (371701/500000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (371701/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 14, 15, 16, 20, 22, 23, 25, 26, 27, 28, 29, 31, 32, 40, 47, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [29, 43, 1, 10, 24, 48, 47], ⟨457, true, (5749/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 23, 19, 20, 48, 47, 12], ⟨579, true, (88799/500000)⟩⟩, ⟨.polynomial 0, [52, 20], ⟨34, true, (362723/500000)⟩⟩, ⟨.polynomial 1, [44, 69, 9], ⟨37, false, (419471/1000000)⟩⟩, ⟨.polynomial 41, [73, 9, 24], ⟨39, true, (218243/500000)⟩⟩, ⟨.polynomial 3, [66, 63, 4], ⟨245, true, (15049/50000)⟩⟩, ⟨.polynomial 43, [51, 4, 50], ⟨569, true, (181799/500000)⟩⟩, ⟨.polynomial 5, [24, 66, 78, 1, 39], ⟨25, true, (255891/1000000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (255891/1000000)⟩, ⟨569, true, (181799/500000)⟩, ⟨245, true, (15049/50000)⟩, ⟨39, true, (218243/500000)⟩, ⟨37, false, (419471/1000000)⟩, ⟨34, true, (362723/500000)⟩, ⟨579, true, (88799/500000)⟩, ⟨457, true, (5749/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [5, 71, 50, 36, 48], ⟨234, true, (503761/1000000)⟩⟩, ⟨.polynomial 61, [49, 44, 24, 72, 62], ⟨23, false, (286973/1000000)⟩⟩, ⟨.polynomial 44, [82, 10, 79, 73, 50], ⟨236, true, (100033/1000000)⟩⟩, ⟨.polynomial 62, [8, 61, 80, 17, 7], ⟨346, true, (220799/1000000)⟩⟩, ⟨.polynomial 63, [81, 19, 80, 62, 8], ⟨368, true, (3739/40000)⟩⟩, ⟨.polynomial 45, [76, 65, 2, 66, 48], ⟨356, true, (43987/200000)⟩⟩, ⟨.polynomial 47, [73, 7, 26, 60, 39], ⟨259, true, (86529/250000)⟩⟩, ⟨.polynomial 64, [86, 38, 80, 77, 36], ⟨129, true, (113043/1000000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (113043/1000000)⟩, ⟨259, true, (86529/250000)⟩, ⟨356, true, (43987/200000)⟩, ⟨368, true, (3739/40000)⟩, ⟨346, true, (220799/1000000)⟩, ⟨236, true, (100033/1000000)⟩, ⟨23, false, (286973/1000000)⟩, ⟨234, true, (503761/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [31, 62, 81, 69, 54], ⟨139, true, (22257/125000)⟩⟩, ⟨.polynomial 49, [73, 63, 0, 66, 43], ⟨149, true, (13961/125000)⟩⟩, ⟨.polynomial 65, [87, 36, 31, 68, 22], ⟨67, true, (3457/25000)⟩⟩, ⟨.polynomial 17, [8, 64, 31, 69, 22], ⟨267, true, (108983/1000000)⟩⟩, ⟨.polynomial 50, [32, 15, 13, 92, 5, 89, 60], ⟨269, true, (28391/125000)⟩⟩, ⟨.polynomial 51, [7, 87, 66, 18, 71, 88, 30], ⟨357, true, (22961/100000)⟩⟩, ⟨.polynomial 66, [79, 24, 71, 36, 75, 88, 49], ⟨57, true, (88277/500000)⟩⟩, ⟨.polynomial 19, [38, 35, 75, 15, 92, 82, 59], ⟨16, true, (294941/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (294941/1000000)⟩, ⟨57, true, (88277/500000)⟩, ⟨357, true, (22961/100000)⟩, ⟨269, true, (28391/125000)⟩, ⟨267, true, (108983/1000000)⟩, ⟨67, true, (3457/25000)⟩, ⟨149, true, (13961/125000)⟩, ⟨139, true, (22257/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [76, 82, 74, 83, 75, 36, 60], ⟨167, true, (124331/1000000)⟩⟩, ⟨.polynomial 54, [57, 65, 42, 78, 96, 82, 88], ⟨14, false, (171911/250000)⟩⟩, ⟨.polynomial 55, [43, 76, 87, 95, 92, 15, 30], ⟨27, true, (15323/100000)⟩⟩, ⟨.polynomial 56, [9, 16, 11, 15, 87, 79, 59], ⟨369, true, (4743/50000)⟩⟩, ⟨.polynomial 57, [81, 94, 44, 34, 43, 27, 68], ⟨147, true, (31397/125000)⟩⟩, ⟨.polynomial 23, [26, 74, 86, 10, 96, 79, 69], ⟨467, true, (127627/1000000)⟩⟩, ⟨.polynomial 25, [22, 70, 93], ⟨23, true, (5011/50000)⟩⟩, ⟨.polynomial 26, [4, 97, 92], ⟨24, true, (33923/100000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (33923/100000)⟩, ⟨23, true, (5011/50000)⟩, ⟨467, true, (127627/1000000)⟩, ⟨147, true, (31397/125000)⟩, ⟨369, true, (4743/50000)⟩, ⟨27, true, (15323/100000)⟩, ⟨14, false, (171911/250000)⟩, ⟨167, true, (124331/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨24, true, (33923/100000)⟩, ⟨23, true, (5011/50000)⟩, ⟨467, true, (127627/1000000)⟩, ⟨147, true, (31397/125000)⟩, ⟨369, true, (4743/50000)⟩, ⟨14, false, (171911/250000)⟩, ⟨167, true, (124331/1000000)⟩, ⟨16, true, (294941/1000000)⟩, ⟨57, true, (88277/500000)⟩, ⟨357, true, (22961/100000)⟩, ⟨269, true, (28391/125000)⟩, ⟨267, true, (108983/1000000)⟩, ⟨67, true, (3457/25000)⟩, ⟨259, true, (86529/250000)⟩, ⟨356, true, (43987/200000)⟩, ⟨368, true, (3739/40000)⟩, ⟨346, true, (220799/1000000)⟩, ⟨236, true, (100033/1000000)⟩, ⟨23, false, (286973/1000000)⟩, ⟨234, true, (503761/1000000)⟩, ⟨25, true, (255891/1000000)⟩, ⟨569, true, (181799/500000)⟩, ⟨245, true, (15049/50000)⟩, ⟨37, false, (419471/1000000)⟩, ⟨34, true, (362723/500000)⟩, ⟨347, true, (270459/1000000)⟩, ⟨378, true, (17827/125000)⟩, ⟨13, true, (465849/1000000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨289, false, (87489/100000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨256, false, (24044264199/62500000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨238, false, (357142637949/1000000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (371701/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 38, 39, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 101, 102, 103] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 67, [42, 66, 16], ⟨46, false, (469131/1000000)⟩⟩, ⟨.polynomial 27, [42, 28, 54], ⟨15, true, (17979/50000)⟩⟩, ⟨.polynomial 28, [43, 68, 16], ⟨56, false, (16773/31250)⟩⟩, ⟨.polynomial 29, [69, 10, 55], ⟨13, true, (480941/1000000)⟩⟩, ⟨.polynomial 30, [70, 16, 54], ⟨37, true, (8107/25000)⟩⟩, ⟨.polynomial 68, [71, 67, 20], ⟨38, true, (11179/40000)⟩⟩, ⟨.polynomial 58, [70, 18, 8], ⟨46, true, (358907/1000000)⟩⟩, ⟨.polynomial 32, [15, 19, 52], ⟨56, true, (203917/500000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (203917/500000)⟩, ⟨46, true, (358907/1000000)⟩, ⟨38, true, (11179/40000)⟩, ⟨37, true, (8107/25000)⟩, ⟨13, true, (480941/1000000)⟩, ⟨56, false, (16773/31250)⟩, ⟨15, true, (17979/50000)⟩, ⟨46, false, (469131/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 69, [46, 66, 17], ⟨237, false, (401951/1000000)⟩⟩, ⟨.polynomial 33, [26, 20, 59], ⟨237, true, (4719/15625)⟩⟩, ⟨.polynomial 59, [27, 20, 14], ⟨239, true, (422021/1000000)⟩⟩, ⟨.polynomial 35, [69, 22, 56], ⟨256, true, (294983/1000000)⟩⟩, ⟨.polynomial 60, [2, 48], ⟨278, true, (98289/500000)⟩⟩, ⟨.polynomial 38, [32], ⟨123, true, (503761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [56, 39, 78, 9, 81, 79], ⟨57, true, (44553/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [57, 40, 79, 10, 57], ⟨347, false, (7313/20000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (7313/20000)⟩, ⟨57, true, (44553/250000)⟩, ⟨123, true, (503761/1000000)⟩, ⟨278, true, (98289/500000)⟩, ⟨256, true, (294983/1000000)⟩, ⟨239, true, (422021/1000000)⟩, ⟨237, true, (4719/15625)⟩, ⟨237, false, (401951/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [57, 30, 8, 82, 17, 77], ⟨236, true, (50951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [58, 31, 9, 83, 22, 46, 66], ⟨146, false, (702461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [41, 68, 30, 84, 12, 44], ⟨368, true, (4679/50000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [18, 21, 31, 83, 13, 74, 0], ⟨378, true, (28769/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [17, 65, 32, 5, 40, 53], ⟨257, false, (873/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [18, 66, 33, 6, 45, 78, 37], ⟨347, true, (273377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [60, 36, 10, 5, 8, 81], ⟨126, true, (287329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,4, true⟩, [61, 37, 11, 6, 62, 53], ⟨346, false, (62901/200000)⟩⟩]
def state20 : List Endpoint := [⟨346, false, (62901/200000)⟩, ⟨126, true, (287329/1000000)⟩, ⟨347, true, (273377/1000000)⟩, ⟨257, false, (873/5000)⟩, ⟨378, true, (28769/200000)⟩, ⟨368, true, (4679/50000)⟩, ⟨146, false, (702461/1000000)⟩, ⟨236, true, (50951/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [62, 38, 12, 7, 62], ⟨356, false, (81919/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [63, 34, 83, 15, 93, 21, 23], ⟨17, true, (253911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [64, 35, 84, 16, 15, 39], ⟨279, true, (99219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [64, 79, 4, 10, 88, 80], ⟨356, true, (44427/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 71, 1, 15, 50, 76, 75], ⟨457, true, (28777/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 35, 31, 32, 76, 75, 50], ⟨579, true, (47439/250000)⟩⟩, ⟨.polynomial 0, [80, 32], ⟨34, true, (727477/1000000)⟩⟩, ⟨.polynomial 1, [73, 95, 9], ⟨37, false, (416553/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, false, (416553/1000000)⟩, ⟨34, true, (727477/1000000)⟩, ⟨579, true, (47439/250000)⟩, ⟨457, true, (28777/250000)⟩, ⟨356, true, (44427/200000)⟩, ⟨279, true, (99219/500000)⟩, ⟨17, true, (253911/1000000)⟩, ⟨356, false, (81919/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, false, (416553/1000000)⟩, ⟨34, true, (727477/1000000)⟩, ⟨579, true, (47439/250000)⟩, ⟨457, true, (28777/250000)⟩, ⟨356, true, (44427/200000)⟩, ⟨17, true, (253911/1000000)⟩, ⟨356, false, (81919/250000)⟩, ⟨346, false, (62901/200000)⟩, ⟨347, true, (273377/1000000)⟩, ⟨257, false, (873/5000)⟩, ⟨378, true, (28769/200000)⟩, ⟨368, true, (4679/50000)⟩, ⟨236, true, (50951/500000)⟩, ⟨347, false, (7313/20000)⟩, ⟨256, true, (294983/1000000)⟩, ⟨237, false, (401951/1000000)⟩, ⟨46, true, (358907/1000000)⟩, ⟨37, true, (8107/25000)⟩, ⟨13, true, (480941/1000000)⟩, ⟨15, true, (17979/50000)⟩, ⟨46, false, (469131/1000000)⟩, ⟨24, true, (33923/100000)⟩, ⟨23, true, (5011/50000)⟩, ⟨467, true, (127627/1000000)⟩, ⟨357, true, (22961/100000)⟩, ⟨267, true, (108983/1000000)⟩, ⟨23, false, (286973/1000000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 20, 23, 25, 27, 28, 30, 31, 32, 33, 34, 41, 43, 50, 60, 61, 62, 64, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [61, 57, 11], ⟨38, true, (13979/50000)⟩⟩, ⟨.polynomial 71, [13, 26, 46], ⟨237, true, (60777/200000)⟩⟩, ⟨.polynomial 3, [57, 55, 5], ⟨245, true, (75277/250000)⟩⟩, ⟨.polynomial 43, [43, 5, 42], ⟨569, true, (93939/250000)⟩⟩, ⟨.polynomial 5, [25, 58, 66, 1, 35], ⟨25, true, (65129/250000)⟩⟩, ⟨.polynomial 6, [6, 61, 31, 34, 42], ⟨234, true, (63441/125000)⟩⟩, ⟨.polynomial 44, [28, 10, 67, 62, 43], ⟨236, true, (51081/500000)⟩⟩, ⟨.polynomial 62, [8, 52, 68, 15, 7], ⟨346, true, (223451/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (223451/1000000)⟩, ⟨236, true, (51081/500000)⟩, ⟨234, true, (63441/125000)⟩, ⟨25, true, (65129/250000)⟩, ⟨569, true, (93939/250000)⟩, ⟨245, true, (75277/250000)⟩, ⟨237, true, (60777/200000)⟩, ⟨38, true, (13979/50000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [69, 18, 7, 53, 8], ⟨368, true, (47267/500000)⟩⟩, ⟨.polynomial 45, [65, 56, 2, 57, 42], ⟨356, true, (222441/1000000)⟩⟩, ⟨.polynomial 65, [71, 33, 26, 55, 17], ⟨67, true, (143869/1000000)⟩⟩, ⟨.polynomial 17, [4, 51, 25, 56, 17], ⟨267, true, (28179/250000)⟩⟩, ⟨.polynomial 18, [29, 67, 71, 10, 25], ⟨27, true, (19971/125000)⟩⟩, ⟨.polynomial 72, [68, 37, 66, 21, 28], ⟨457, true, (14547/125000)⟩⟩, ⟨.polynomial 51, [4, 73, 54, 15, 59, 74, 34], ⟨357, true, (115671/500000)⟩⟩, ⟨.polynomial 66, [67, 20, 59, 32, 63, 74, 43], ⟨57, true, (22539/125000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (22539/125000)⟩, ⟨357, true, (115671/500000)⟩, ⟨457, true, (14547/125000)⟩, ⟨27, true, (19971/125000)⟩, ⟨267, true, (28179/250000)⟩, ⟨67, true, (143869/1000000)⟩, ⟨356, true, (222441/1000000)⟩, ⟨368, true, (47267/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 19, [34, 30, 63, 11, 77, 70, 50], ⟨16, true, (304293/1000000)⟩⟩, ⟨.polynomial 53, [64, 70, 62, 71, 63, 31, 51], ⟨167, true, (124853/1000000)⟩⟩, ⟨.polynomial 54, [49, 55, 39, 66, 80, 70, 74], ⟨14, false, (42519/62500)⟩⟩, ⟨.polynomial 57, [67, 78, 38, 27, 37, 5, 56], ⟨147, true, (262933/1000000)⟩⟩, ⟨.polynomial 23, [21, 60, 72, 9, 80, 65, 57], ⟨467, true, (64419/500000)⟩⟩, ⟨.polynomial 25, [16, 58, 77], ⟨23, true, (20969/200000)⟩⟩, ⟨.polynomial 26, [9, 81, 77], ⟨24, true, (43221/125000)⟩⟩, ⟨.polynomial 67, [61, 84, 15], ⟨46, false, (466479/1000000)⟩⟩]
def state24 : List Endpoint := [⟨46, false, (466479/1000000)⟩, ⟨24, true, (43221/125000)⟩, ⟨23, true, (20969/200000)⟩, ⟨467, true, (64419/500000)⟩, ⟨147, true, (262933/1000000)⟩, ⟨14, false, (42519/62500)⟩, ⟨167, true, (124853/1000000)⟩, ⟨16, true, (304293/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [61, 42, 72], ⟨15, true, (23417/62500)⟩⟩, ⟨.polynomial 28, [62, 86, 15], ⟨56, false, (53423/100000)⟩⟩, ⟨.polynomial 29, [87, 9, 73], ⟨13, true, (490293/1000000)⟩⟩, ⟨.polynomial 30, [88, 16, 72], ⟨37, true, (329869/1000000)⟩⟩, ⟨.polynomial 68, [89, 85, 19], ⟨38, true, (140267/500000)⟩⟩, ⟨.polynomial 58, [88, 18, 8], ⟨46, true, (365707/1000000)⟩⟩, ⟨.polynomial 32, [14, 19, 70], ⟨56, true, (417181/1000000)⟩⟩, ⟨.polynomial 69, [65, 84, 16], ⟨237, false, (400219/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, false, (400219/1000000)⟩, ⟨56, true, (417181/1000000)⟩, ⟨46, true, (365707/1000000)⟩, ⟨38, true, (140267/500000)⟩, ⟨37, true, (329869/1000000)⟩, ⟨13, true, (490293/1000000)⟩, ⟨56, false, (53423/100000)⟩, ⟨15, true, (23417/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [25, 20, 77], ⟨237, true, (153939/500000)⟩⟩, ⟨.polynomial 34, [88, 86, 19], ⟨245, true, (37797/125000)⟩⟩, ⟨.polynomial 35, [87, 22, 74], ⟨256, true, (74679/250000)⟩⟩, ⟨.polynomial 38, [29], ⟨123, true, (63441/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [74, 44, 95, 8, 74], ⟨347, false, (360061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [75, 45, 96, 9, 12, 85, 81], ⟨157, true, (296107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [75, 28, 7, 99, 16, 94], ⟨236, true, (103409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [76, 29, 8, 100, 20, 67, 83], ⟨146, false, (140009/200000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (140009/200000)⟩, ⟨236, true, (103409/1000000)⟩, ⟨157, true, (296107/1000000)⟩, ⟨347, false, (360061/1000000)⟩, ⟨123, true, (63441/125000)⟩, ⟨256, true, (74679/250000)⟩, ⟨245, true, (37797/125000)⟩, ⟨237, true, (153939/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨146, false, (140009/200000)⟩, ⟨236, true, (103409/1000000)⟩, ⟨157, true, (296107/1000000)⟩, ⟨347, false, (360061/1000000)⟩, ⟨123, true, (63441/125000)⟩, ⟨256, true, (74679/250000)⟩, ⟨245, true, (37797/125000)⟩, ⟨237, true, (153939/500000)⟩, ⟨237, false, (400219/1000000)⟩, ⟨46, true, (365707/1000000)⟩, ⟨38, true, (140267/500000)⟩, ⟨37, true, (329869/1000000)⟩, ⟨13, true, (490293/1000000)⟩, ⟨56, false, (53423/100000)⟩, ⟨15, true, (23417/62500)⟩, ⟨46, false, (466479/1000000)⟩, ⟨24, true, (43221/125000)⟩, ⟨23, true, (20969/200000)⟩, ⟨467, true, (64419/500000)⟩, ⟨147, true, (262933/1000000)⟩, ⟨167, true, (124853/1000000)⟩, ⟨57, true, (22539/125000)⟩, ⟨357, true, (115671/500000)⟩, ⟨267, true, (28179/250000)⟩, ⟨67, true, (143869/1000000)⟩, ⟨356, true, (222441/1000000)⟩, ⟨346, true, (223451/1000000)⟩, ⟨25, true, (65129/250000)⟩, ⟨569, true, (93939/250000)⟩, ⟨37, false, (416553/1000000)⟩, ⟨34, true, (727477/1000000)⟩, ⟨257, false, (873/5000)⟩, ⟨378, true, (28769/200000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 28, 29, 30, 32, 35, 36, 40, 41, 49, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [29, 51, 24, 67, 27, 40, 31], ⟨256, false, (47731/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [30, 52, 25, 68, 11, 33], ⟨368, true, (94747/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [17, 20, 26, 67, 12, 58, 0], ⟨378, true, (145143/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [16, 49, 27, 24, 30, 2], ⟨257, false, (20899/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [17, 50, 28, 25, 34, 62, 30], ⟨347, true, (6887/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [45, 30, 10, 6, 9, 65], ⟨126, true, (146347/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,4, true⟩, [46, 31, 11, 7, 47, 41], ⟨346, false, (310587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [47, 32, 12, 8, 47], ⟨356, false, (80609/250000)⟩⟩]
def state27 : List Endpoint := [⟨356, false, (80609/250000)⟩, ⟨346, false, (310587/1000000)⟩, ⟨126, true, (146347/500000)⟩, ⟨347, true, (6887/25000)⟩, ⟨257, false, (20899/125000)⟩, ⟨378, true, (145143/1000000)⟩, ⟨368, true, (94747/1000000)⟩, ⟨256, false, (47731/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [48, 30, 67, 15, 76, 20, 22], ⟨17, true, (263681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [48, 62, 3, 10, 71, 63], ⟨356, true, (223909/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 30, 28, 29, 58, 57, 38], ⟨579, true, (199201/1000000)⟩⟩, ⟨.polynomial 0, [62, 29], ⟨34, true, (45543/62500)⟩⟩, ⟨.polynomial 1, [56, 77, 7], ⟨37, false, (8289/20000)⟩⟩, ⟨.polynomial 70, [80, 76, 11], ⟨38, true, (280747/1000000)⟩⟩, ⟨.polynomial 71, [15, 37, 65], ⟨237, true, (2473/8000)⟩⟩, ⟨.polynomial 73, [17, 61, 35], ⟨156, true, (12849/25000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (12849/25000)⟩, ⟨237, true, (2473/8000)⟩, ⟨38, true, (280747/1000000)⟩, ⟨37, false, (8289/20000)⟩, ⟨34, true, (45543/62500)⟩, ⟨579, true, (199201/1000000)⟩, ⟨356, true, (223909/1000000)⟩, ⟨17, true, (263681/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [62, 5, 61], ⟨569, true, (385201/1000000)⟩⟩, ⟨.polynomial 5, [33, 77, 85, 23, 54], ⟨25, true, (265051/1000000)⟩⟩, ⟨.polynomial 44, [35, 8, 85, 80, 61], ⟨236, true, (10359/100000)⟩⟩, ⟨.polynomial 62, [7, 70, 86, 14, 6], ⟨346, true, (225329/1000000)⟩⟩, ⟨.polynomial 63, [87, 17, 6, 71, 7], ⟨368, true, (95567/1000000)⟩⟩, ⟨.polynomial 45, [83, 74, 2, 75, 60], ⟨356, true, (112061/500000)⟩⟩, ⟨.polynomial 65, [89, 40, 31, 73, 15], ⟨67, true, (148083/1000000)⟩⟩, ⟨.polynomial 17, [4, 69, 28, 74, 15], ⟨267, true, (29009/250000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (29009/250000)⟩, ⟨67, true, (148083/1000000)⟩, ⟨356, true, (112061/500000)⟩, ⟨368, true, (95567/1000000)⟩, ⟨346, true, (225329/1000000)⟩, ⟨236, true, (10359/100000)⟩, ⟨25, true, (265051/1000000)⟩, ⟨569, true, (385201/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [35, 85, 89, 9, 27], ⟨27, true, (33009/200000)⟩⟩, ⟨.polynomial 72, [86, 47, 84, 20, 33], ⟨457, true, (117771/1000000)⟩⟩, ⟨.polynomial 74, [86, 93, 10, 43, 31, 38, 69], ⟨126, true, (299793/1000000)⟩⟩, ⟨.polynomial 51, [5, 92, 73, 15, 78, 93, 42], ⟨357, true, (116617/500000)⟩⟩, ⟨.polynomial 66, [86, 19, 78, 39, 82, 93, 62], ⟨57, true, (7319/40000)⟩⟩, ⟨.polynomial 19, [41, 34, 82, 11, 96, 89, 69], ⟨16, true, (38901/125000)⟩⟩, ⟨.polynomial 53, [83, 89, 81, 90, 82, 35, 70], ⟨167, true, (31333/250000)⟩⟩, ⟨.polynomial 54, [68, 74, 47, 85, 99, 89, 93], ⟨14, false, (673301/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, false, (673301/1000000)⟩, ⟨167, true, (31333/250000)⟩, ⟨16, true, (38901/125000)⟩, ⟨57, true, (7319/40000)⟩, ⟨357, true, (116617/500000)⟩, ⟨126, true, (299793/1000000)⟩, ⟨457, true, (117771/1000000)⟩, ⟨27, true, (33009/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨14, false, (673301/1000000)⟩, ⟨167, true, (31333/250000)⟩, ⟨16, true, (38901/125000)⟩, ⟨57, true, (7319/40000)⟩, ⟨357, true, (116617/500000)⟩, ⟨126, true, (299793/1000000)⟩, ⟨457, true, (117771/1000000)⟩, ⟨27, true, (33009/200000)⟩, ⟨267, true, (29009/250000)⟩, ⟨67, true, (148083/1000000)⟩, ⟨356, true, (112061/500000)⟩, ⟨368, true, (95567/1000000)⟩, ⟨346, true, (225329/1000000)⟩, ⟨236, true, (10359/100000)⟩, ⟨25, true, (265051/1000000)⟩, ⟨569, true, (385201/1000000)⟩, ⟨37, false, (8289/20000)⟩, ⟨34, true, (45543/62500)⟩, ⟨347, true, (6887/25000)⟩, ⟨257, false, (20899/125000)⟩, ⟨378, true, (145143/1000000)⟩, ⟨13, true, (490293/1000000)⟩, ⟨15, true, (23417/62500)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨234, false, (615638469431/1000000000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (21707056613/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 27, 28, 29, 44, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [44, 55, 22, 18, 21, 6, 33], ⟨147, true, (135401/500000)⟩⟩, ⟨.polynomial 23, [18, 37, 49, 10, 57, 42, 34], ⟨467, true, (32429/250000)⟩⟩, ⟨.polynomial 25, [16, 35, 54], ⟨23, true, (5469/50000)⟩⟩, ⟨.polynomial 26, [10, 58, 54], ⟨24, true, (70209/200000)⟩⟩, ⟨.polynomial 67, [38, 61, 16], ⟨46, false, (464601/1000000)⟩⟩, ⟨.polynomial 27, [38, 26, 49], ⟨15, true, (48003/125000)⟩⟩, ⟨.polynomial 29, [63, 8, 49], ⟨13, true, (62151/125000)⟩⟩, ⟨.polynomial 30, [64, 16, 48], ⟨37, true, (334083/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (334083/1000000)⟩, ⟨13, true, (62151/125000)⟩, ⟨15, true, (48003/125000)⟩, ⟨46, false, (464601/1000000)⟩, ⟨24, true, (70209/200000)⟩, ⟨23, true, (5469/50000)⟩, ⟨467, true, (32429/250000)⟩, ⟨147, true, (135401/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [65, 61, 19], ⟨38, true, (281567/1000000)⟩⟩, ⟨.polynomial 58, [64, 18, 7], ⟨46, true, (370799/1000000)⟩⟩, ⟨.polynomial 32, [13, 19, 46], ⟨56, true, (212029/500000)⟩⟩, ⟨.polynomial 69, [41, 60, 15], ⟨237, false, (398327/1000000)⟩⟩, ⟨.polynomial 33, [25, 20, 53], ⟨237, true, (156313/500000)⟩⟩, ⟨.polynomial 34, [64, 62, 19], ⟨245, true, (303771/1000000)⟩⟩, ⟨.polynomial 35, [63, 22, 50], ⟨256, true, (75509/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [49, 33, 70, 7, 49], ⟨347, false, (355847/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (355847/1000000)⟩, ⟨256, true, (75509/250000)⟩, ⟨245, true, (303771/1000000)⟩, ⟨237, true, (156313/500000)⟩, ⟨237, false, (398327/1000000)⟩, ⟨56, true, (212029/500000)⟩, ⟨46, true, (370799/1000000)⟩, ⟨38, true, (281567/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [50, 34, 71, 8, 10, 60, 56], ⟨157, true, (60003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [50, 27, 6, 74, 14, 69], ⟨236, true, (26203/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [51, 28, 7, 75, 18, 42, 58], ⟨146, false, (174463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [52, 23, 22, 11, 52], ⟨57, false, (141177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [36, 61, 29, 77, 53, 0], ⟨56, false, (132927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [37, 62, 30, 78, 35, 51, 40], ⟨256, false, (377429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [38, 63, 31, 79, 13, 42], ⟨368, true, (95751/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [18, 21, 32, 78, 14, 69, 0], ⟨378, true, (73099/500000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (73099/500000)⟩, ⟨368, true, (95751/1000000)⟩, ⟨256, false, (377429/1000000)⟩, ⟨56, false, (132927/250000)⟩, ⟨57, false, (141177/500000)⟩, ⟨146, false, (174463/250000)⟩, ⟨236, true, (26203/250000)⟩, ⟨157, true, (60003/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [3, 60, 33, 27, 38, 2], ⟨257, false, (159939/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [4, 61, 34, 28, 42, 73, 37], ⟨347, true, (138649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,4, true⟩, [56, 36, 11, 8, 57, 51], ⟨346, false, (30707/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [57, 37, 12, 9, 57], ⟨356, false, (317713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [58, 32, 77, 15, 86, 21, 22], ⟨17, true, (270449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [58, 72, 34, 11, 81, 73], ⟨356, true, (5639/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 31, 28, 29, 68, 67, 45], ⟨579, true, (51597/250000)⟩⟩, ⟨.polynomial 0, [72, 29], ⟨34, true, (364783/500000)⟩⟩]
def state34 : List Endpoint := [⟨34, true, (364783/500000)⟩, ⟨579, true, (51597/250000)⟩, ⟨356, true, (5639/25000)⟩, ⟨17, true, (270449/1000000)⟩, ⟨356, false, (317713/1000000)⟩, ⟨346, false, (30707/100000)⟩, ⟨347, true, (138649/500000)⟩, ⟨257, false, (159939/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 1, [66, 87, 6], ⟨37, false, (51579/125000)⟩⟩, ⟨.polynomial 70, [90, 86, 10], ⟨38, true, (281751/1000000)⟩⟩, ⟨.polynomial 71, [16, 42, 75], ⟨237, true, (39231/125000)⟩⟩, ⟨.polynomial 73, [18, 71, 36], ⟨156, true, (518347/1000000)⟩⟩, ⟨.polynomial 43, [72, 5, 71], ⟨569, true, (98097/250000)⟩⟩, ⟨.polynomial 75, [5, 31, 30, 93, 70], ⟨14, true, (91353/200000)⟩⟩, ⟨.polynomial 5, [34, 88, 96, 24, 65], ⟨25, true, (16797/62500)⟩⟩, ⟨.polynomial 44, [36, 9, 96, 91, 72], ⟨236, true, (104997/1000000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (104997/1000000)⟩, ⟨25, true, (16797/62500)⟩, ⟨14, true, (91353/200000)⟩, ⟨569, true, (98097/250000)⟩, ⟨156, true, (518347/1000000)⟩, ⟨237, true, (39231/125000)⟩, ⟨38, true, (281751/1000000)⟩, ⟨37, false, (51579/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨236, true, (104997/1000000)⟩, ⟨25, true, (16797/62500)⟩, ⟨14, true, (91353/200000)⟩, ⟨569, true, (98097/250000)⟩, ⟨156, true, (518347/1000000)⟩, ⟨237, true, (39231/125000)⟩, ⟨38, true, (281751/1000000)⟩, ⟨37, false, (51579/125000)⟩, ⟨34, true, (364783/500000)⟩, ⟨17, true, (270449/1000000)⟩, ⟨356, false, (317713/1000000)⟩, ⟨346, false, (30707/100000)⟩, ⟨347, true, (138649/500000)⟩, ⟨257, false, (159939/1000000)⟩, ⟨378, true, (73099/500000)⟩, ⟨347, false, (355847/1000000)⟩, ⟨256, true, (75509/250000)⟩, ⟨245, true, (303771/1000000)⟩, ⟨237, false, (398327/1000000)⟩, ⟨46, true, (370799/1000000)⟩, ⟨37, true, (334083/1000000)⟩, ⟨13, true, (62151/125000)⟩, ⟨15, true, (48003/125000)⟩, ⟨46, false, (464601/1000000)⟩, ⟨24, true, (70209/200000)⟩, ⟨23, true, (5469/50000)⟩, ⟨467, true, (32429/250000)⟩, ⟨357, true, (116617/500000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 24, 25, 26, 28, 30, 32, 33, 34, 35, 36, 37, 38, 44, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [8, 45, 60, 12, 7], ⟨346, true, (226929/1000000)⟩⟩, ⟨.polynomial 63, [61, 15, 7, 46, 8], ⟨368, true, (24113/250000)⟩⟩, ⟨.polynomial 45, [58, 49, 2, 50, 36], ⟨356, true, (112889/500000)⟩⟩, ⟨.polynomial 76, [27, 47, 5, 20, 35], ⟨45, true, (43627/200000)⟩⟩, ⟨.polynomial 65, [64, 30, 23, 49, 15], ⟨67, true, (151587/1000000)⟩⟩, ⟨.polynomial 17, [5, 45, 21, 50, 15], ⟨267, true, (23829/200000)⟩⟩, ⟨.polynomial 18, [26, 61, 65, 11, 21], ⟨27, true, (33867/200000)⟩⟩, ⟨.polynomial 72, [62, 34, 60, 19, 25], ⟨457, true, (119197/1000000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (119197/1000000)⟩, ⟨27, true, (33867/200000)⟩, ⟨267, true, (23829/200000)⟩, ⟨67, true, (151587/1000000)⟩, ⟨45, true, (43627/200000)⟩, ⟨356, true, (112889/500000)⟩, ⟨368, true, (24113/250000)⟩, ⟨346, true, (226929/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [62, 68, 12, 33, 24, 29, 45], ⟨126, true, (12299/40000)⟩⟩, ⟨.polynomial 51, [6, 68, 49, 17, 54, 5, 32], ⟨357, true, (234897/1000000)⟩⟩, ⟨.polynomial 77, [27, 19, 54, 3, 64, 69, 42], ⟨57, true, (185329/1000000)⟩⟩, ⟨.polynomial 19, [32, 27, 58, 12, 71, 65, 46], ⟨16, true, (316813/1000000)⟩⟩, ⟨.polynomial 53, [59, 65, 57, 66, 58, 28, 47], ⟨167, true, (62879/500000)⟩⟩, ⟨.polynomial 54, [45, 50, 37, 61, 74, 65, 69], ⟨14, false, (10432/15625)⟩⟩, ⟨.polynomial 57, [62, 73, 36, 26, 35, 6, 51], ⟨147, true, (276449/1000000)⟩⟩, ⟨.polynomial 23, [23, 55, 67, 10, 11, 60, 52], ⟨467, true, (130549/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (130549/1000000)⟩, ⟨147, true, (276449/1000000)⟩, ⟨14, false, (10432/15625)⟩, ⟨167, true, (62879/500000)⟩, ⟨16, true, (316813/1000000)⟩, ⟨57, true, (185329/1000000)⟩, ⟨357, true, (234897/1000000)⟩, ⟨126, true, (12299/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [17, 53, 72], ⟨23, true, (113081/1000000)⟩⟩, ⟨.polynomial 26, [10, 76, 72], ⟨24, true, (71067/200000)⟩⟩, ⟨.polynomial 67, [56, 78, 17], ⟨46, false, (463001/1000000)⟩⟩, ⟨.polynomial 27, [56, 40, 67], ⟨15, true, (390939/1000000)⟩⟩, ⟨.polynomial 29, [80, 8, 67], ⟨13, true, (502813/1000000)⟩⟩, ⟨.polynomial 30, [81, 16, 66], ⟨37, true, (337587/1000000)⟩⟩, ⟨.polynomial 68, [82, 79, 20], ⟨38, true, (70613/250000)⟩⟩, ⟨.polynomial 32, [12, 18, 63], ⟨56, true, (107479/250000)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (107479/250000)⟩, ⟨38, true, (70613/250000)⟩, ⟨37, true, (337587/1000000)⟩, ⟨13, true, (502813/1000000)⟩, ⟨15, true, (390939/1000000)⟩, ⟨46, false, (463001/1000000)⟩, ⟨24, true, (71067/200000)⟩, ⟨23, true, (113081/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [59, 77, 14], ⟨237, false, (49583/125000)⟩⟩, ⟨.polynomial 33, [25, 19, 70], ⟨237, true, (158571/500000)⟩⟩, ⟨.polynomial 34, [81, 79, 18], ⟨245, true, (305197/1000000)⟩⟩, ⟨.polynomial 35, [80, 21, 67], ⟨256, true, (61029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [66, 40, 87, 6, 66], ⟨347, false, (352343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [67, 41, 88, 7, 9, 77, 73], ⟨157, true, (15151/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [67, 27, 6, 90, 13, 86], ⟨236, true, (106009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [68, 28, 7, 91, 17, 60, 75], ⟨146, false, (139199/200000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (139199/200000)⟩, ⟨236, true, (106009/1000000)⟩, ⟨157, true, (15151/50000)⟩, ⟨347, false, (352343/1000000)⟩, ⟨256, true, (61029/200000)⟩, ⟨245, true, (305197/1000000)⟩, ⟨237, true, (158571/500000)⟩, ⟨237, false, (49583/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [69, 22, 21, 10, 69], ⟨57, false, (277187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [40, 78, 28, 93, 70, 0], ⟨56, false, (529143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [41, 79, 29, 94, 35, 69, 47], ⟨256, false, (37343/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [42, 80, 30, 95, 12, 49], ⟨368, true, (9661/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,7, true⟩, [43, 81, 31, 96, 95, 7], ⟨467, false, (172559/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [18, 21, 32, 96, 14, 87, 1], ⟨378, true, (147143/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [4, 78, 33, 27, 39, 3], ⟨257, false, (9599/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [5, 79, 34, 28, 47, 91, 38], ⟨347, true, (278961/1000000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (278961/1000000)⟩, ⟨257, false, (9599/62500)⟩, ⟨378, true, (147143/1000000)⟩, ⟨467, false, (172559/1000000)⟩, ⟨368, true, (9661/100000)⟩, ⟨256, false, (37343/100000)⟩, ⟨56, false, (529143/1000000)⟩, ⟨57, false, (277187/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨347, true, (278961/1000000)⟩, ⟨257, false, (9599/62500)⟩, ⟨378, true, (147143/1000000)⟩, ⟨467, false, (172559/1000000)⟩, ⟨368, true, (9661/100000)⟩, ⟨146, false, (139199/200000)⟩, ⟨236, true, (106009/1000000)⟩, ⟨157, true, (15151/50000)⟩, ⟨347, false, (352343/1000000)⟩, ⟨256, true, (61029/200000)⟩, ⟨245, true, (305197/1000000)⟩, ⟨237, true, (158571/500000)⟩, ⟨237, false, (49583/125000)⟩, ⟨56, true, (107479/250000)⟩, ⟨37, true, (337587/1000000)⟩, ⟨13, true, (502813/1000000)⟩, ⟨15, true, (390939/1000000)⟩, ⟨46, false, (463001/1000000)⟩, ⟨24, true, (71067/200000)⟩, ⟨23, true, (113081/1000000)⟩, ⟨467, true, (130549/1000000)⟩, ⟨147, true, (276449/1000000)⟩, ⟨167, true, (62879/500000)⟩, ⟨357, true, (234897/1000000)⟩, ⟨126, true, (12299/40000)⟩, ⟨267, true, (23829/200000)⟩, ⟨45, true, (43627/200000)⟩, ⟨356, true, (112889/500000)⟩, ⟨569, true, (98097/250000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨349, true, (436597058727/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 34, 36, 37, 43, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [36, 27, 9, 6, 36], ⟨356, false, (313407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [37, 24, 55, 12, 63, 16, 17], ⟨17, true, (276009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [37, 50, 26, 8, 59, 51], ⟨356, true, (226969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 25, 23, 24, 46, 45, 31], ⟨579, true, (52979/250000)⟩⟩, ⟨.polynomial 0, [50, 24], ⟨34, true, (730399/1000000)⟩⟩, ⟨.polynomial 1, [44, 65, 5], ⟨37, false, (410969/1000000)⟩⟩, ⟨.polynomial 70, [67, 64, 10], ⟨38, true, (28261/100000)⟩⟩, ⟨.polynomial 71, [13, 32, 53], ⟨237, true, (159077/500000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (159077/500000)⟩, ⟨38, true, (28261/100000)⟩, ⟨37, false, (410969/1000000)⟩, ⟨34, true, (730399/1000000)⟩, ⟨579, true, (52979/250000)⟩, ⟨356, true, (226969/1000000)⟩, ⟨17, true, (276009/1000000)⟩, ⟨356, false, (313407/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 73, [15, 49, 30], ⟨156, true, (260889/500000)⟩⟩, ⟨.polynomial 43, [50, 5, 49], ⟨569, true, (99479/250000)⟩⟩, ⟨.polynomial 75, [5, 26, 25, 36, 48], ⟨14, true, (465147/1000000)⟩⟩, ⟨.polynomial 5, [29, 66, 73, 21, 44], ⟨25, true, (271791/1000000)⟩⟩, ⟨.polynomial 61, [50, 47, 27, 69, 61], ⟨23, false, (50493/200000)⟩⟩, ⟨.polynomial 44, [32, 10, 74, 70, 51], ⟨236, true, (13271/125000)⟩⟩, ⟨.polynomial 62, [9, 60, 75, 14, 8], ⟨346, true, (57103/250000)⟩⟩, ⟨.polynomial 63, [76, 17, 8, 61, 9], ⟨368, true, (389/4000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (389/4000)⟩, ⟨346, true, (57103/250000)⟩, ⟨236, true, (13271/125000)⟩, ⟨23, false, (50493/200000)⟩, ⟨25, true, (271791/1000000)⟩, ⟨14, true, (465147/1000000)⟩, ⟨569, true, (99479/250000)⟩, ⟨156, true, (260889/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [73, 64, 2, 65, 51], ⟨356, true, (56789/250000)⟩⟩, ⟨.polynomial 76, [35, 62, 6, 27, 50], ⟨45, true, (222543/1000000)⟩⟩, ⟨.polynomial 16, [79, 59, 31, 64, 17], ⟨67, true, (155169/1000000)⟩⟩, ⟨.polynomial 17, [5, 60, 28, 65, 18], ⟨267, true, (30513/250000)⟩⟩, ⟨.polynomial 18, [34, 76, 80, 12, 28], ⟨27, true, (173081/1000000)⟩⟩, ⟨.polynomial 72, [77, 44, 75, 21, 33], ⟨457, true, (30119/250000)⟩⟩, ⟨.polynomial 74, [77, 83, 13, 41, 31, 37, 60], ⟨126, true, (157011/500000)⟩⟩, ⟨.polynomial 51, [6, 83, 64, 18, 69, 5, 40], ⟨357, true, (118519/500000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (118519/500000)⟩, ⟨126, true, (157011/500000)⟩, ⟨457, true, (30119/250000)⟩, ⟨27, true, (173081/1000000)⟩, ⟨267, true, (30513/250000)⟩, ⟨67, true, (155169/1000000)⟩, ⟨45, true, (222543/1000000)⟩, ⟨356, true, (56789/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [34, 22, 69, 3, 79, 84, 57], ⟨57, true, (188349/1000000)⟩⟩, ⟨.polynomial 19, [40, 34, 73, 13, 86, 80, 61], ⟨16, true, (321697/1000000)⟩⟩, ⟨.polynomial 53, [74, 80, 72, 81, 73, 35, 62], ⟨167, true, (63079/500000)⟩⟩, ⟨.polynomial 54, [60, 65, 45, 76, 89, 80, 84], ⟨14, false, (663053/1000000)⟩⟩, ⟨.polynomial 57, [77, 88, 44, 28, 43, 6, 66], ⟨147, true, (140507/500000)⟩⟩, ⟨.polynomial 23, [24, 70, 82, 10, 11, 75, 67], ⟨467, true, (32939/250000)⟩⟩, ⟨.polynomial 24, [83, 70, 73, 76, 80, 71, 33], ⟨359, true, (366443/1000000)⟩⟩, ⟨.polynomial 25, [19, 69, 88], ⟨23, true, (2903/25000)⟩⟩]
def state44 : List Endpoint := [⟨23, true, (2903/25000)⟩, ⟨359, true, (366443/1000000)⟩, ⟨467, true, (32939/250000)⟩, ⟨147, true, (140507/500000)⟩, ⟨14, false, (663053/1000000)⟩, ⟨167, true, (63079/500000)⟩, ⟨16, true, (321697/1000000)⟩, ⟨57, true, (188349/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨23, true, (2903/25000)⟩, ⟨359, true, (366443/1000000)⟩, ⟨467, true, (32939/250000)⟩, ⟨147, true, (140507/500000)⟩, ⟨14, false, (663053/1000000)⟩, ⟨167, true, (63079/500000)⟩, ⟨16, true, (321697/1000000)⟩, ⟨57, true, (188349/1000000)⟩, ⟨357, true, (118519/500000)⟩, ⟨126, true, (157011/500000)⟩, ⟨457, true, (30119/250000)⟩, ⟨27, true, (173081/1000000)⟩, ⟨267, true, (30513/250000)⟩, ⟨67, true, (155169/1000000)⟩, ⟨45, true, (222543/1000000)⟩, ⟨356, true, (56789/250000)⟩, ⟨368, true, (389/4000)⟩, ⟨346, true, (57103/250000)⟩, ⟨236, true, (13271/125000)⟩, ⟨23, false, (50493/200000)⟩, ⟨25, true, (271791/1000000)⟩, ⟨569, true, (99479/250000)⟩, ⟨37, false, (410969/1000000)⟩, ⟨34, true, (730399/1000000)⟩, ⟨347, true, (278961/1000000)⟩, ⟨257, false, (9599/62500)⟩, ⟨378, true, (147143/1000000)⟩, ⟨13, true, (502813/1000000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 32, 33, 34, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [11, 58, 54], ⟨24, true, (359081/1000000)⟩⟩, ⟨.polynomial 67, [39, 60, 18], ⟨46, false, (230759/500000)⟩⟩, ⟨.polynomial 27, [39, 29, 50], ⟨15, true, (6196/15625)⟩⟩, ⟨.polynomial 29, [62, 9, 50], ⟨13, true, (507697/1000000)⟩⟩, ⟨.polynomial 30, [63, 17, 49], ⟨37, true, (341169/1000000)⟩⟩, ⟨.polynomial 68, [64, 61, 21], ⟨38, true, (1133/4000)⟩⟩, ⟨.polynomial 32, [13, 19, 46], ⟨56, true, (218259/500000)⟩⟩, ⟨.polynomial 69, [42, 59, 15], ⟨237, false, (394523/1000000)⟩⟩]
def state45 : List Endpoint := [⟨237, false, (394523/1000000)⟩, ⟨56, true, (218259/500000)⟩, ⟨38, true, (1133/4000)⟩, ⟨37, true, (341169/1000000)⟩, ⟨13, true, (507697/1000000)⟩, ⟨15, true, (6196/15625)⟩, ⟨46, false, (230759/500000)⟩, ⟨24, true, (359081/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [26, 20, 53], ⟨237, true, (16061/50000)⟩⟩, ⟨.polynomial 34, [63, 61, 19], ⟨245, true, (76619/250000)⟩⟩, ⟨.polynomial 35, [62, 22, 50], ⟨256, true, (77013/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [49, 35, 69, 6, 49], ⟨347, false, (348761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [49, 27, 5, 71, 12, 67], ⟨236, true, (21401/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [50, 28, 6, 72, 17, 42, 57], ⟨146, false, (347231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [51, 22, 21, 9, 51], ⟨57, false, (33933/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [37, 60, 28, 74, 52, 0], ⟨56, false, (526551/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, false, (526551/1000000)⟩, ⟨57, false, (33933/125000)⟩, ⟨146, false, (347231/500000)⟩, ⟨236, true, (21401/200000)⟩, ⟨347, false, (348761/1000000)⟩, ⟨256, true, (77013/250000)⟩, ⟨245, true, (76619/250000)⟩, ⟨237, true, (16061/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [38, 61, 29, 75, 36, 51, 41], ⟨256, false, (92471/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [39, 62, 30, 76, 11, 43], ⟨368, true, (19479/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [16, 20, 31, 76, 12, 67, 0], ⟨378, true, (74099/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [3, 59, 32, 26, 39, 2], ⟨257, false, (2951/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [4, 60, 33, 27, 43, 71, 37], ⟨347, true, (35089/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [56, 36, 10, 8, 56], ⟨356, false, (4836/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,9, true⟩, [57, 37, 11, 9, 55, 23], ⟨369, false, (255387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [58, 31, 75, 14, 83, 19, 20], ⟨17, true, (140399/500000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (140399/500000)⟩, ⟨369, false, (255387/1000000)⟩, ⟨356, false, (4836/15625)⟩, ⟨347, true, (35089/125000)⟩, ⟨257, false, (2951/20000)⟩, ⟨378, true, (74099/500000)⟩, ⟨368, true, (19479/200000)⟩, ⟨256, false, (92471/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [58, 71, 33, 11, 79, 72], ⟨356, true, (228141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [17, 70, 37, 12, 15, 76, 35], ⟨456, true, (43389/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [9, 66, 38, 78, 16, 0], ⟨457, true, (60347/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 32, 29, 30, 69, 68, 48], ⟨579, true, (3381/15625)⟩⟩, ⟨.polynomial 0, [73, 30], ⟨34, true, (365803/500000)⟩⟩, ⟨.polynomial 1, [67, 87, 8], ⟨37, false, (204609/500000)⟩⟩, ⟨.polynomial 70, [89, 86, 12], ⟨38, true, (56679/200000)⟩⟩, ⟨.polynomial 71, [18, 43, 76], ⟨237, true, (322057/1000000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (322057/1000000)⟩, ⟨38, true, (56679/200000)⟩, ⟨37, false, (204609/500000)⟩, ⟨34, true, (365803/500000)⟩, ⟨579, true, (3381/15625)⟩, ⟨457, true, (60347/500000)⟩, ⟨456, true, (43389/250000)⟩, ⟨356, true, (228141/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨237, true, (322057/1000000)⟩, ⟨38, true, (56679/200000)⟩, ⟨37, false, (204609/500000)⟩, ⟨34, true, (365803/500000)⟩, ⟨579, true, (3381/15625)⟩, ⟨457, true, (60347/500000)⟩, ⟨456, true, (43389/250000)⟩, ⟨356, true, (228141/1000000)⟩, ⟨17, true, (140399/500000)⟩, ⟨369, false, (255387/1000000)⟩, ⟨356, false, (4836/15625)⟩, ⟨347, true, (35089/125000)⟩, ⟨257, false, (2951/20000)⟩, ⟨378, true, (74099/500000)⟩, ⟨56, false, (526551/1000000)⟩, ⟨347, false, (348761/1000000)⟩, ⟨256, true, (77013/250000)⟩, ⟨237, false, (394523/1000000)⟩, ⟨56, true, (218259/500000)⟩, ⟨37, true, (341169/1000000)⟩, ⟨13, true, (507697/1000000)⟩, ⟨15, true, (6196/15625)⟩, ⟨46, false, (230759/500000)⟩, ⟨24, true, (359081/1000000)⟩, ⟨23, true, (2903/25000)⟩, ⟨357, true, (118519/500000)⟩, ⟨45, true, (222543/1000000)⟩, ⟨23, false, (50493/200000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 40, 46, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [54, 52, 5], ⟨245, true, (153347/500000)⟩⟩, ⟨.polynomial 43, [41, 5, 40], ⟨569, true, (25149/62500)⟩⟩, ⟨.polynomial 75, [5, 23, 22, 28, 39], ⟨14, true, (474417/1000000)⟩⟩, ⟨.polynomial 5, [26, 56, 63, 2, 35], ⟨25, true, (274473/1000000)⟩⟩, ⟨.polynomial 6, [7, 59, 31, 34, 41], ⟨234, true, (260661/500000)⟩⟩, ⟨.polynomial 61, [42, 39, 25, 60, 53], ⟨23, false, (123953/500000)⟩⟩, ⟨.polynomial 44, [30, 13, 65, 61, 43], ⟨236, true, (107139/1000000)⟩⟩, ⟨.polynomial 62, [10, 52, 66, 18, 9], ⟨346, true, (115031/500000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (115031/500000)⟩, ⟨236, true, (107139/1000000)⟩, ⟨23, false, (123953/500000)⟩, ⟨234, true, (260661/500000)⟩, ⟨25, true, (274473/1000000)⟩, ⟨14, true, (474417/1000000)⟩, ⟨569, true, (25149/62500)⟩, ⟨245, true, (153347/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [67, 21, 9, 53, 10], ⟨368, true, (19617/200000)⟩⟩, ⟨.polynomial 45, [64, 56, 2, 57, 43], ⟨356, true, (228299/1000000)⟩⟩, ⟨.polynomial 76, [33, 54, 7, 9, 42], ⟨45, true, (5681/25000)⟩⟩, ⟨.polynomial 16, [70, 51, 29, 56, 21], ⟨67, true, (159109/1000000)⟩⟩, ⟨.polynomial 17, [5, 52, 28, 57, 22], ⟨267, true, (31189/250000)⟩⟩, ⟨.polynomial 18, [32, 67, 71, 13, 28], ⟨27, true, (88427/500000)⟩⟩, ⟨.polynomial 72, [68, 39, 66, 25, 31], ⟨457, true, (1907/15625)⟩⟩, ⟨.polynomial 51, [5, 73, 55, 18, 60, 4, 37], ⟨357, true, (11961/50000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (11961/50000)⟩, ⟨457, true, (1907/15625)⟩, ⟨27, true, (88427/500000)⟩, ⟨267, true, (31189/250000)⟩, ⟨67, true, (159109/1000000)⟩, ⟨45, true, (5681/25000)⟩, ⟨356, true, (228299/1000000)⟩, ⟨368, true, (19617/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 77, [15, 24, 60, 2, 69, 74, 48], ⟨57, true, (191143/1000000)⟩⟩, ⟨.polynomial 78, [54, 49, 65, 40, 37, 16, 12], ⟨15, false, (302737/500000)⟩⟩, ⟨.polynomial 19, [38, 34, 65, 14, 77, 71, 53], ⟨16, true, (65227/200000)⟩⟩, ⟨.polynomial 53, [66, 71, 64, 72, 65, 35, 54], ⟨167, true, (126531/1000000)⟩⟩, ⟨.polynomial 54, [52, 57, 43, 68, 80, 71, 75], ⟨14, false, (4119/6250)⟩⟩, ⟨.polynomial 57, [69, 79, 42, 32, 41, 6, 58], ⟨147, true, (285303/1000000)⟩⟩, ⟨.polynomial 22, [25, 62, 80, 12, 41, 28, 36], ⟨347, true, (281991/1000000)⟩⟩, ⟨.polynomial 23, [26, 63, 74, 11, 12, 68, 60], ⟨467, true, (1331/10000)⟩⟩]
def state51 : List Endpoint := [⟨467, true, (1331/10000)⟩, ⟨347, true, (281991/1000000)⟩, ⟨147, true, (285303/1000000)⟩, ⟨14, false, (4119/6250)⟩, ⟨167, true, (126531/1000000)⟩, ⟨16, true, (65227/200000)⟩, ⟨15, false, (302737/500000)⟩, ⟨57, true, (191143/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [20, 61, 79], ⟨23, true, (59401/500000)⟩⟩, ⟨.polynomial 26, [11, 83, 79], ⟨24, true, (181427/500000)⟩⟩, ⟨.polynomial 67, [64, 85, 18], ⟨46, false, (114967/250000)⟩⟩, ⟨.polynomial 79, [65, 85, 4], ⟨37, false, (407939/1000000)⟩⟩, ⟨.polynomial 27, [65, 48, 76], ⟨15, true, (100357/250000)⟩⟩, ⟨.polynomial 80, [48, 12, 13], ⟨35, true, (192883/250000)⟩⟩, ⟨.polynomial 29, [89, 11, 77], ⟨13, true, (102427/200000)⟩⟩, ⟨.polynomial 30, [90, 19, 76], ⟨37, true, (345109/1000000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (345109/1000000)⟩, ⟨13, true, (102427/200000)⟩, ⟨35, true, (192883/250000)⟩, ⟨15, true, (100357/250000)⟩, ⟨37, false, (407939/1000000)⟩, ⟨46, false, (114967/250000)⟩, ⟨24, true, (181427/500000)⟩, ⟨23, true, (59401/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 68, [91, 88, 23], ⟨38, true, (56817/200000)⟩⟩, ⟨.polynomial 32, [16, 21, 73], ⟨56, true, (110813/250000)⟩⟩, ⟨.polynomial 69, [69, 86, 18], ⟨237, false, (392341/1000000)⟩⟩, ⟨.polynomial 33, [28, 22, 80], ⟨237, true, (64979/200000)⟩⟩, ⟨.polynomial 34, [90, 88, 21], ⟨245, true, (19253/62500)⟩⟩, ⟨.polynomial 35, [89, 24, 77], ⟨256, true, (77689/250000)⟩⟩, ⟨.polynomial 81, [28, 47, 36], ⟨359, true, (5864/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [77, 16, 97, 7, 9, 28], ⟨57, true, (191811/1000000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (191811/1000000)⟩, ⟨359, true, (5864/15625)⟩, ⟨256, true, (77689/250000)⟩, ⟨245, true, (19253/62500)⟩, ⟨237, true, (64979/200000)⟩, ⟨237, false, (392341/1000000)⟩, ⟨56, true, (110813/250000)⟩, ⟨38, true, (56817/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨57, true, (191811/1000000)⟩, ⟨359, true, (5864/15625)⟩, ⟨256, true, (77689/250000)⟩, ⟨245, true, (19253/62500)⟩, ⟨237, true, (64979/200000)⟩, ⟨237, false, (392341/1000000)⟩, ⟨56, true, (110813/250000)⟩, ⟨38, true, (56817/200000)⟩, ⟨37, true, (345109/1000000)⟩, ⟨13, true, (102427/200000)⟩, ⟨35, true, (192883/250000)⟩, ⟨15, true, (100357/250000)⟩, ⟨37, false, (407939/1000000)⟩, ⟨46, false, (114967/250000)⟩, ⟨24, true, (181427/500000)⟩, ⟨23, true, (59401/500000)⟩, ⟨467, true, (1331/10000)⟩, ⟨347, true, (281991/1000000)⟩, ⟨147, true, (285303/1000000)⟩, ⟨14, false, (4119/6250)⟩, ⟨167, true, (126531/1000000)⟩, ⟨16, true, (65227/200000)⟩, ⟨15, false, (302737/500000)⟩, ⟨357, true, (11961/50000)⟩, ⟨457, true, (1907/15625)⟩, ⟨267, true, (31189/250000)⟩, ⟨67, true, (159109/1000000)⟩, ⟨45, true, (5681/25000)⟩, ⟨356, true, (228299/1000000)⟩, ⟨23, false, (123953/500000)⟩, ⟨25, true, (274473/1000000)⟩, ⟨569, true, (25149/62500)⟩, ⟨34, true, (365803/500000)⟩, ⟨257, false, (2951/20000)⟩, ⟨378, true, (74099/500000)⟩, ⟨135, false, (849671/1000000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨13, false, (39474864989/62500000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 34, 36, 38, 43, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [45, 17, 65, 8, 45], ⟨347, false, (344821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [45, 29, 7, 67, 16, 63], ⟨236, true, (53941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [46, 30, 8, 68, 21, 38, 53], ⟨146, false, (1109/1600)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [47, 26, 3, 11, 47], ⟨57, false, (132671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [47, 58, 25, 70, 26, 39], ⟨156, false, (172151/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [17, 57, 31, 71, 49, 1], ⟨56, false, (104551/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [18, 58, 32, 72, 36, 48, 39], ⟨256, false, (182631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [19, 59, 33, 73, 39, 24], ⟨346, true, (9243/40000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (9243/40000)⟩, ⟨256, false, (182631/500000)⟩, ⟨56, false, (104551/200000)⟩, ⟨156, false, (172151/250000)⟩, ⟨57, false, (132671/500000)⟩, ⟨146, false, (1109/1600)⟩, ⟨236, true, (53941/500000)⟩, ⟨347, false, (344821/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [20, 60, 34, 74, 18, 31], ⟨356, true, (115213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [21, 61, 35, 75, 16, 43], ⟨368, true, (98549/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [23, 26, 36, 75, 17, 66, 0], ⟨378, true, (37357/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [5, 58, 37, 11, 41, 4], ⟨257, false, (70139/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [6, 59, 38, 12, 44, 70, 4], ⟨347, true, (283367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [55, 4, 15, 11, 55], ⟨356, false, (305923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,9, true⟩, [56, 5, 16, 12, 54, 15], ⟨369, false, (50009/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [57, 38, 74, 19, 82, 24, 26], ⟨17, true, (285097/1000000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (285097/1000000)⟩, ⟨369, false, (50009/200000)⟩, ⟨356, false, (305923/1000000)⟩, ⟨347, true, (283367/1000000)⟩, ⟨257, false, (70139/500000)⟩, ⟨378, true, (37357/250000)⟩, ⟨368, true, (98549/1000000)⟩, ⟨356, true, (115213/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [21, 68, 41, 14, 19, 74, 40], ⟨456, true, (175129/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [10, 64, 42, 76, 20, 0], ⟨457, true, (61511/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 38, 34, 36, 67, 66, 49], ⟨579, true, (55087/250000)⟩⟩, ⟨.polynomial 0, [71, 35], ⟨34, true, (14659/20000)⟩⟩, ⟨.polynomial 82, [65, 86, 12], ⟨46, false, (91771/200000)⟩⟩, ⟨.polynomial 1, [66, 86, 8], ⟨37, false, (406563/1000000)⟩⟩, ⟨.polynomial 83, [30, 22, 45], ⟨35, true, (38807/50000)⟩⟩, ⟨.polynomial 70, [89, 86, 13], ⟨38, true, (284549/1000000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (284549/1000000)⟩, ⟨35, true, (38807/50000)⟩, ⟨37, false, (406563/1000000)⟩, ⟨46, false, (91771/200000)⟩, ⟨34, true, (14659/20000)⟩, ⟨579, true, (55087/250000)⟩, ⟨457, true, (61511/500000)⟩, ⟨456, true, (175129/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 42, [24, 50, 71], ⟨56, true, (5549/12500)⟩⟩, ⟨.polynomial 71, [23, 50, 77], ⟨237, true, (162819/500000)⟩⟩, ⟨.polynomial 3, [87, 85, 8], ⟨245, true, (154511/500000)⟩⟩, ⟨.polynomial 43, [74, 8, 73], ⟨569, true, (101587/250000)⟩⟩, ⟨.polynomial 75, [8, 39, 37, 55, 72], ⟨14, true, (1933/4000)⟩⟩, ⟨.polynomial 5, [43, 89, 96, 2, 68], ⟨25, true, (277261/1000000)⟩⟩, ⟨.polynomial 6, [10, 92, 59, 67, 74], ⟨234, true, (130949/250000)⟩⟩, ⟨.polynomial 61, [75, 72, 40, 93, 86], ⟨23, false, (121881/500000)⟩⟩]
def state57 : List Endpoint := [⟨23, false, (121881/500000)⟩, ⟨234, true, (130949/250000)⟩, ⟨25, true, (277261/1000000)⟩, ⟨14, true, (1933/4000)⟩, ⟨569, true, (101587/250000)⟩, ⟨245, true, (154511/500000)⟩, ⟨237, true, (162819/500000)⟩, ⟨56, true, (5549/12500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨23, false, (121881/500000)⟩, ⟨234, true, (130949/250000)⟩, ⟨25, true, (277261/1000000)⟩, ⟨14, true, (1933/4000)⟩, ⟨569, true, (101587/250000)⟩, ⟨245, true, (154511/500000)⟩, ⟨237, true, (162819/500000)⟩, ⟨56, true, (5549/12500)⟩, ⟨38, true, (284549/1000000)⟩, ⟨35, true, (38807/50000)⟩, ⟨37, false, (406563/1000000)⟩, ⟨46, false, (91771/200000)⟩, ⟨34, true, (14659/20000)⟩, ⟨456, true, (175129/1000000)⟩, ⟨17, true, (285097/1000000)⟩, ⟨369, false, (50009/200000)⟩, ⟨356, false, (305923/1000000)⟩, ⟨347, true, (283367/1000000)⟩, ⟨257, false, (70139/500000)⟩, ⟨378, true, (37357/250000)⟩, ⟨356, true, (115213/500000)⟩, ⟨56, false, (104551/200000)⟩, ⟨156, false, (172151/250000)⟩, ⟨347, false, (344821/1000000)⟩, ⟨256, true, (77689/250000)⟩, ⟨237, false, (392341/1000000)⟩, ⟨37, true, (345109/1000000)⟩, ⟨13, true, (102427/200000)⟩, ⟨15, true, (100357/250000)⟩, ⟨24, true, (181427/500000)⟩, ⟨23, true, (59401/500000)⟩, ⟨357, true, (11961/50000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨345, true, (150329/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 31, 34, 37, 40, 41, 43, 46, 47, 55, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [30, 20, 61, 57, 39], ⟨236, true, (108179/1000000)⟩⟩, ⟨.polynomial 7, [10, 52, 9, 54, 41], ⟨358, true, (146829/1000000)⟩⟩, ⟨.polynomial 84, [11, 49, 63, 33, 12], ⟨356, true, (11613/50000)⟩⟩, ⟨.polynomial 63, [64, 22, 11, 50, 13], ⟨368, true, (9927/100000)⟩⟩, ⟨.polynomial 76, [33, 50, 7, 9, 39], ⟨45, true, (232281/1000000)⟩⟩, ⟨.polynomial 85, [33, 9, 12, 48, 27], ⟨59, true, (148419/500000)⟩⟩, ⟨.polynomial 86, [63, 51, 11, 4, 40], ⟨345, true, (150423/1000000)⟩⟩, ⟨.polynomial 16, [68, 49, 14, 54, 23], ⟨67, true, (81611/500000)⟩⟩]
def state58 : List Endpoint := [⟨67, true, (81611/500000)⟩, ⟨345, true, (150423/1000000)⟩, ⟨59, true, (148419/500000)⟩, ⟨45, true, (232281/1000000)⟩, ⟨368, true, (9927/100000)⟩, ⟨356, true, (11613/50000)⟩, ⟨358, true, (146829/1000000)⟩, ⟨236, true, (108179/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [7, 50, 32, 55, 24], ⟨267, true, (25471/200000)⟩⟩, ⟨.polynomial 18, [35, 65, 69, 15, 32], ⟨27, true, (180903/1000000)⟩⟩, ⟨.polynomial 72, [66, 41, 64, 27, 35], ⟨457, true, (123873/1000000)⟩⟩, ⟨.polynomial 51, [8, 71, 53, 23, 58, 6, 22], ⟨357, true, (48541/200000)⟩⟩, ⟨.polynomial 77, [17, 26, 58, 2, 67, 72, 47], ⟨57, true, (194099/1000000)⟩⟩, ⟨.polynomial 78, [52, 48, 63, 42, 40, 18, 14], ⟨15, false, (9256/15625)⟩⟩, ⟨.polynomial 19, [41, 38, 63, 16, 75, 69, 52], ⟨16, true, (330291/1000000)⟩⟩, ⟨.polynomial 53, [64, 69, 62, 70, 63, 39, 53], ⟨167, true, (63439/500000)⟩⟩]
def state59 : List Endpoint := [⟨167, true, (63439/500000)⟩, ⟨16, true, (330291/1000000)⟩, ⟨15, false, (9256/15625)⟩, ⟨57, true, (194099/1000000)⟩, ⟨357, true, (48541/200000)⟩, ⟨457, true, (123873/1000000)⟩, ⟨27, true, (180903/1000000)⟩, ⟨267, true, (25471/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 54, [51, 55, 45, 66, 78, 9, 73], ⟨14, false, (327493/500000)⟩⟩, ⟨.polynomial 57, [67, 77, 45, 34, 44, 6, 56], ⟨147, true, (289909/1000000)⟩⟩, ⟨.polynomial 22, [30, 60, 78, 15, 44, 31, 39], ⟨347, true, (287329/1000000)⟩⟩, ⟨.polynomial 23, [31, 61, 12, 11, 14, 66, 58], ⟨467, true, (8409/62500)⟩⟩, ⟨.polynomial 25, [22, 59, 77], ⟨23, true, (12159/100000)⟩⟩, ⟨.polynomial 26, [11, 81, 77], ⟨24, true, (366903/1000000)⟩⟩, ⟨.polynomial 79, [62, 82, 3], ⟨37, false, (402601/1000000)⟩⟩, ⟨.polynomial 27, [62, 50, 73], ⟨15, true, (202933/500000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (202933/500000)⟩, ⟨37, false, (402601/1000000)⟩, ⟨24, true, (366903/1000000)⟩, ⟨23, true, (12159/100000)⟩, ⟨467, true, (8409/62500)⟩, ⟨347, true, (287329/1000000)⟩, ⟨147, true, (289909/1000000)⟩, ⟨14, false, (327493/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 80, [50, 11, 12], ⟨35, true, (781913/1000000)⟩⟩, ⟨.polynomial 29, [86, 10, 74], ⟨13, true, (516291/1000000)⟩⟩, ⟨.polynomial 30, [87, 18, 73], ⟨37, true, (174611/500000)⟩⟩, ⟨.polynomial 68, [88, 85, 23], ⟨38, true, (28527/100000)⟩⟩, ⟨.polynomial 32, [15, 20, 70], ⟨56, true, (450321/1000000)⟩⟩, ⟨.polynomial 69, [67, 83, 17], ⟨237, false, (48607/125000)⟩⟩, ⟨.polynomial 34, [86, 84, 19], ⟨245, true, (309873/1000000)⟩⟩, ⟨.polynomial 35, [85, 22, 73], ⟨256, true, (62671/200000)⟩⟩]
def state61 : List Endpoint := [⟨256, true, (62671/200000)⟩, ⟨245, true, (309873/1000000)⟩, ⟨237, false, (48607/125000)⟩, ⟨56, true, (450321/1000000)⟩, ⟨38, true, (28527/100000)⟩, ⟨37, true, (174611/500000)⟩, ⟨13, true, (516291/1000000)⟩, ⟨35, true, (781913/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨256, true, (62671/200000)⟩, ⟨245, true, (309873/1000000)⟩, ⟨237, false, (48607/125000)⟩, ⟨56, true, (450321/1000000)⟩, ⟨38, true, (28527/100000)⟩, ⟨37, true, (174611/500000)⟩, ⟨13, true, (516291/1000000)⟩, ⟨35, true, (781913/1000000)⟩, ⟨15, true, (202933/500000)⟩, ⟨37, false, (402601/1000000)⟩, ⟨24, true, (366903/1000000)⟩, ⟨23, true, (12159/100000)⟩, ⟨467, true, (8409/62500)⟩, ⟨347, true, (287329/1000000)⟩, ⟨147, true, (289909/1000000)⟩, ⟨14, false, (327493/500000)⟩, ⟨167, true, (63439/500000)⟩, ⟨15, false, (9256/15625)⟩, ⟨357, true, (48541/200000)⟩, ⟨457, true, (123873/1000000)⟩, ⟨267, true, (25471/200000)⟩, ⟨67, true, (81611/500000)⟩, ⟨345, true, (150423/1000000)⟩, ⟨59, true, (148419/500000)⟩, ⟨45, true, (232281/1000000)⟩, ⟨356, true, (11613/50000)⟩, ⟨23, false, (121881/500000)⟩, ⟨25, true, (277261/1000000)⟩, ⟨569, true, (101587/250000)⟩, ⟨34, true, (14659/20000)⟩, ⟨369, false, (50009/200000)⟩, ⟨257, false, (70139/500000)⟩, ⟨378, true, (37357/250000)⟩, ⟨134, false, (427658206299/500000000000)⟩, ⟨345, false, (128299/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨239, false, (724561/1000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 26, 27, 29, 32, 34, 36, 44, 47, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 81, [25, 30, 28], ⟨359, true, (388563/1000000)⟩⟩, ⟨.polynomial 87, [23], ⟨135, false, (849577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [43, 15, 61, 7, 9, 26], ⟨57, true, (196487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [44, 16, 62, 8, 44], ⟨347, false, (85177/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [45, 17, 63, 9, 44, 26], ⟨357, false, (4729/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [45, 30, 8, 65, 16, 61], ⟨236, true, (54599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [46, 31, 9, 66, 21, 39, 53], ⟨146, false, (345551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, false⟩, [47, 25, 4, 12, 48, 31], ⟨47, false, (142029/1000000)⟩⟩]
def state62 : List Endpoint := [⟨47, false, (142029/1000000)⟩, ⟨146, false, (345551/500000)⟩, ⟨236, true, (54599/500000)⟩, ⟨357, false, (4729/15625)⟩, ⟨347, false, (85177/250000)⟩, ⟨57, true, (196487/1000000)⟩, ⟨135, false, (849577/1000000)⟩, ⟨359, true, (388563/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [48, 26, 5, 13, 48], ⟨57, false, (16109/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [18, 57, 30, 69, 50, 1], ⟨46, false, (113507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [19, 58, 31, 70, 50, 1], ⟨56, false, (103333/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [20, 59, 32, 71, 38, 50, 42], ⟨256, false, (14327/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [21, 60, 33, 72, 41, 25], ⟨346, true, (117841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [22, 61, 34, 73, 20, 31], ⟨356, true, (59171/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [23, 62, 35, 74, 18, 46], ⟨368, true, (50207/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [5, 27, 36, 74, 19, 66, 0], ⟨378, true, (75747/500000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (75747/500000)⟩, ⟨368, true, (50207/500000)⟩, ⟨356, true, (59171/250000)⟩, ⟨346, true, (117841/500000)⟩, ⟨256, false, (14327/40000)⟩, ⟨56, false, (103333/200000)⟩, ⟨46, false, (113507/250000)⟩, ⟨57, false, (16109/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [5, 59, 37, 13, 45, 38, 3], ⟨347, true, (143851/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [56, 3, 17, 11, 56], ⟨356, false, (37751/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,9, true⟩, [57, 4, 18, 12, 55, 17], ⟨369, false, (30431/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [21, 67, 39, 13, 20, 41, 38], ⟨456, true, (44263/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [8, 63, 40, 73, 21, 0], ⟨457, true, (126429/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 37, 33, 35, 66, 65, 49], ⟨579, true, (44889/200000)⟩⟩, ⟨.polynomial 0, [70, 34], ⟨34, true, (367197/500000)⟩⟩, ⟨.polynomial 1, [64, 82, 6], ⟨37, false, (100557/250000)⟩⟩]
def state64 : List Endpoint := [⟨37, false, (100557/250000)⟩, ⟨34, true, (367197/500000)⟩, ⟨579, true, (44889/200000)⟩, ⟨457, true, (126429/1000000)⟩, ⟨456, true, (44263/250000)⟩, ⟨369, false, (30431/125000)⟩, ⟨356, false, (37751/125000)⟩, ⟨347, true, (143851/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 83, [29, 21, 42], ⟨35, true, (394207/500000)⟩⟩, ⟨.polynomial 70, [85, 82, 10], ⟨38, true, (143207/500000)⟩⟩, ⟨.polynomial 71, [20, 46, 74], ⟨237, true, (329553/1000000)⟩⟩, ⟨.polynomial 3, [82, 80, 6], ⟨245, true, (312429/1000000)⟩⟩, ⟨.polynomial 43, [71, 6, 70], ⟨569, true, (82089/200000)⟩⟩, ⟨.polynomial 75, [6, 37, 35, 53, 69], ⟨14, true, (491943/1000000)⟩⟩, ⟨.polynomial 5, [40, 84, 91, 2, 66], ⟨25, true, (5607/20000)⟩⟩, ⟨.polynomial 6, [8, 87, 57, 65, 71], ⟨234, true, (526227/1000000)⟩⟩]
def state65 : List Endpoint := [⟨234, true, (526227/1000000)⟩, ⟨25, true, (5607/20000)⟩, ⟨14, true, (491943/1000000)⟩, ⟨569, true, (82089/200000)⟩, ⟨245, true, (312429/1000000)⟩, ⟨237, true, (329553/1000000)⟩, ⟨38, true, (143207/500000)⟩, ⟨35, true, (394207/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨234, true, (526227/1000000)⟩, ⟨25, true, (5607/20000)⟩, ⟨14, true, (491943/1000000)⟩, ⟨569, true, (82089/200000)⟩, ⟨245, true, (312429/1000000)⟩, ⟨237, true, (329553/1000000)⟩, ⟨38, true, (143207/500000)⟩, ⟨35, true, (394207/500000)⟩, ⟨37, false, (100557/250000)⟩, ⟨34, true, (367197/500000)⟩, ⟨456, true, (44263/250000)⟩, ⟨369, false, (30431/125000)⟩, ⟨356, false, (37751/125000)⟩, ⟨347, true, (143851/500000)⟩, ⟨378, true, (75747/500000)⟩, ⟨356, true, (59171/250000)⟩, ⟨256, false, (14327/40000)⟩, ⟨56, false, (103333/200000)⟩, ⟨46, false, (113507/250000)⟩, ⟨357, false, (4729/15625)⟩, ⟨347, false, (85177/250000)⟩, ⟨135, false, (849577/1000000)⟩, ⟨256, true, (62671/200000)⟩, ⟨237, false, (48607/125000)⟩, ⟨37, true, (174611/500000)⟩, ⟨13, true, (516291/1000000)⟩, ⟨15, true, (202933/500000)⟩, ⟨24, true, (366903/1000000)⟩, ⟨23, true, (12159/100000)⟩, ⟨15, false, (9256/15625)⟩, ⟨357, true, (48541/200000)⟩, ⟨345, true, (150423/1000000)⟩, ⟨59, true, (148419/500000)⟩, ⟨258, false, (91338192773/125000000000)⟩, ⟨124, false, (86891945489/100000000000)⟩, ⟨123, false, (78947441999/125000000000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (72341793701/500000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (371701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (371701/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (73093688673/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 20, 21, 22, 27, 28, 30, 32, 34, 37, 38, 40, 42, 43, 49, 50, 54, 55, 67, 68, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [28, 15, 55, 51, 37], ⟨236, true, (109831/1000000)⟩⟩, ⟨.polynomial 7, [8, 47, 7, 32, 39], ⟨358, true, (148679/1000000)⟩⟩, ⟨.polynomial 84, [9, 45, 57, 32, 10], ⟨356, true, (238407/1000000)⟩⟩, ⟨.polynomial 63, [58, 17, 9, 46, 11], ⟨368, true, (101249/1000000)⟩⟩, ⟨.polynomial 76, [31, 46, 6, 8, 38], ⟨45, true, (29747/125000)⟩⟩, ⟨.polynomial 88, [6, 8, 37, 27, 22], ⟨259, true, (50343/125000)⟩⟩, ⟨.polynomial 86, [57, 47, 10, 4, 39], ⟨345, true, (151899/1000000)⟩⟩, ⟨.polynomial 14, [11, 46, 55, 17, 23], ⟨457, true, (127093/1000000)⟩⟩]
def state66 : List Endpoint := [⟨457, true, (127093/1000000)⟩, ⟨345, true, (151899/1000000)⟩, ⟨259, true, (50343/125000)⟩, ⟨45, true, (29747/125000)⟩, ⟨368, true, (101249/1000000)⟩, ⟨356, true, (238407/1000000)⟩, ⟨358, true, (148679/1000000)⟩, ⟨236, true, (109831/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 48, [33, 48, 61, 53, 37], ⟨139, true, (98881/500000)⟩⟩, ⟨.polynomial 49, [56, 49, 0, 51, 30], ⟨149, true, (7191/62500)⟩⟩, ⟨.polynomial 17, [9, 49, 32, 53, 22], ⟨267, true, (26063/200000)⟩⟩, ⟨.polynomial 18, [35, 61, 65, 16, 31], ⟨27, true, (185279/1000000)⟩⟩, ⟨.polynomial 89, [0, 42, 36, 60, 35], ⟨57, true, (199163/1000000)⟩⟩, ⟨.polynomial 90, [37, 52, 0, 56, 32], ⟨67, true, (168507/1000000)⟩⟩, ⟨.polynomial 51, [11, 68, 53, 23, 57, 9, 32], ⟨357, true, (248007/1000000)⟩⟩, ⟨.polynomial 19, [40, 37, 59, 16, 70, 64, 51], ⟨16, true, (334321/1000000)⟩⟩]
def state67 : List Endpoint := [⟨16, true, (334321/1000000)⟩, ⟨357, true, (248007/1000000)⟩, ⟨67, true, (168507/1000000)⟩, ⟨57, true, (199163/1000000)⟩, ⟨27, true, (185279/1000000)⟩, ⟨267, true, (26063/200000)⟩, ⟨149, true, (7191/62500)⟩, ⟨139, true, (98881/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [33, 51, 17, 60, 38, 41, 61], ⟨26, false, (186253/1000000)⟩⟩, ⟨.polynomial 57, [62, 71, 43, 30, 42, 9, 54], ⟨147, true, (148011/500000)⟩⟩, ⟨.polynomial 22, [27, 57, 72, 15, 42, 28, 35], ⟨347, true, (36847/125000)⟩⟩, ⟨.polynomial 23, [28, 58, 12, 5, 14, 62, 56], ⟨467, true, (68277/500000)⟩⟩, ⟨.polynomial 25, [21, 57, 71], ⟨23, true, (124679/1000000)⟩⟩, ⟨.polynomial 26, [9, 75, 71], ⟨24, true, (371279/1000000)⟩⟩, ⟨.polynomial 92, [5, 39, 44], ⟨25, false, (389563/1000000)⟩⟩, ⟨.polynomial 79, [47, 77, 4], ⟨34, true, (368499/500000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (368499/500000)⟩, ⟨25, false, (389563/1000000)⟩, ⟨24, true, (371279/1000000)⟩, ⟨23, true, (124679/1000000)⟩, ⟨467, true, (68277/500000)⟩, ⟨347, true, (36847/125000)⟩, ⟨147, true, (148011/500000)⟩, ⟨26, false, (186253/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨34, true, (368499/500000)⟩, ⟨25, false, (389563/1000000)⟩, ⟨24, true, (371279/1000000)⟩, ⟨23, true, (124679/1000000)⟩, ⟨467, true, (68277/500000)⟩, ⟨347, true, (36847/125000)⟩, ⟨147, true, (148011/500000)⟩, ⟨16, true, (334321/1000000)⟩, ⟨357, true, (248007/1000000)⟩, ⟨67, true, (168507/1000000)⟩, ⟨57, true, (199163/1000000)⟩, ⟨27, true, (185279/1000000)⟩, ⟨267, true, (26063/200000)⟩, ⟨149, true, (7191/62500)⟩, ⟨457, true, (127093/1000000)⟩, ⟨345, true, (151899/1000000)⟩, ⟨259, true, (50343/125000)⟩, ⟨45, true, (29747/125000)⟩, ⟨368, true, (101249/1000000)⟩, ⟨356, true, (238407/1000000)⟩, ⟨236, true, (109831/1000000)⟩, ⟨234, true, (526227/1000000)⟩, ⟨25, true, (5607/20000)⟩, ⟨569, true, (82089/200000)⟩, ⟨369, false, (30431/125000)⟩, ⟨37, true, (174611/500000)⟩, ⟨235, false, (724561/1000000)⟩, ⟨35, false, (849671/1000000)⟩, ⟨34, false, (78292943387/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 35, 48, 60, 61, 62, 63, 64, 67, 68, 70, 72, 74, 75, 76, 77, 78, 79, 80] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 79, [28, 39, 5], ⟨37, false, (197577/500000)⟩⟩, ⟨.polynomial 80, [26, 11, 9], ⟨35, true, (99549/125000)⟩⟩, ⟨.polynomial 29, [42, 9, 34], ⟨13, true, (520321/1000000)⟩⟩, ⟨.polynomial 30, [43, 12, 34], ⟨37, true, (354507/1000000)⟩⟩, ⟨.polynomial 68, [44, 41, 22], ⟨38, true, (287249/1000000)⟩⟩, ⟨.polynomial 58, [44, 14, 9], ⟨46, true, (398061/1000000)⟩⟩, ⟨.polynomial 32, [16, 15, 35], ⟨56, true, (46067/100000)⟩⟩, ⟨.polynomial 69, [33, 41, 15], ⟨237, false, (191777/500000)⟩⟩]
def state69 : List Endpoint := [⟨237, false, (191777/500000)⟩, ⟨56, true, (46067/100000)⟩, ⟨46, true, (398061/1000000)⟩, ⟨38, true, (287249/1000000)⟩, ⟨37, true, (354507/1000000)⟩, ⟨13, true, (520321/1000000)⟩, ⟨35, true, (99549/125000)⟩, ⟨37, false, (197577/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 33, [0, 20, 39], ⟨236, false, (160239/1000000)⟩⟩, ⟨.polynomial 33, [29, 21, 40], ⟨237, true, (166573/500000)⟩⟩, ⟨.polynomial 34, [45, 44, 24], ⟨245, true, (313093/1000000)⟩⟩, ⟨.polynomial 35, [45, 23, 40], ⟨256, true, (63263/200000)⟩⟩, ⟨.polynomial 81, [31, 36, 35], ⟨359, true, (101351/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [41, 18, 52, 9, 11, 30], ⟨57, true, (202353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [41, 33, 7, 54, 17, 50], ⟨236, true, (3467/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [42, 34, 8, 55, 42], ⟨356, false, (296001/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, false, (296001/1000000)⟩, ⟨236, true, (3467/31250)⟩, ⟨57, true, (202353/1000000)⟩, ⟨359, true, (101351/250000)⟩, ⟨256, true, (63263/200000)⟩, ⟨245, true, (313093/1000000)⟩, ⟨237, true, (166573/500000)⟩, ⟨236, false, (160239/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [43, 24, 2, 12, 43], ⟨57, false, (247157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,5, false⟩, [44, 25, 3, 13, 39, 43], ⟨257, false, (25787/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [17, 49, 27, 58, 45, 1], ⟨56, false, (253949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [18, 50, 28, 59, 41, 45, 1], ⟨256, false, (347873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [19, 51, 29, 60, 20, 25], ⟨346, true, (242829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [20, 52, 30, 61, 19, 29], ⟨356, true, (1229/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [3, 51, 31, 8, 22, 37, 1], ⟨347, true, (147631/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [3, 52, 35, 57, 49, 14], ⟨237, false, (379993/1000000)⟩⟩]
def state71 : List Endpoint := [⟨237, false, (379993/1000000)⟩, ⟨347, true, (147631/500000)⟩, ⟨356, true, (1229/5000)⟩, ⟨346, true, (242829/1000000)⟩, ⟨256, false, (347873/1000000)⟩, ⟨56, false, (253949/500000)⟩, ⟨257, false, (25787/200000)⟩, ⟨57, false, (247157/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [4, 53, 36, 58, 60, 2], ⟨357, true, (50249/200000)⟩⟩]
def state72 : List Endpoint := [⟨357, true, (50249/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-124679/1000000),[])]
def factor1 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((389563/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-287249/1000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-368499/500000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-99549/125000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-520321/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-526227/1000000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-347/500),[])]
def factor10 : Polynomial := [((686907/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-50343/125000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-101351/250000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-7191/62500),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3467/31250),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((160239/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-82089/200000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-334321/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((296001/1000000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-185279/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-166573/500000),[])]
def factor24 : Polynomial := [(-1,[2, 9]), (1,[1, 9]), ((379993/1000000),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-147631/500000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-50249/200000),[])]
def factor27 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-148011/500000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-46067/100000),[])]
def factor29 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-398061/1000000),[])]
def factor31 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-354507/1000000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-63263/200000),[])]
def factor36 : Polynomial := [(1,[5]),(-1,[3])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation42
def factor42 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor43 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-371279/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (124679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((124679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, false, (389563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((389563/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (287249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((287249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (368499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((368499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (99549/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((99549/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (520321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((520321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (526227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((526227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (313093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((313093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (50343/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((50343/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (101351/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((101351/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (7191/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((7191/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (3467/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3467/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (160239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((160239/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (82089/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((82089/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (334321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((334321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (296001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((296001/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (185279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((185279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (166573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((166573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, false, (379993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,7)) ≤ (((379993/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (147631/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((147631/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (50249/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((50249/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (148011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((148011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (46067/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((46067/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (398061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((398061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (354507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((354507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (63263/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((63263/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation42.terms (by simpa [CoordinateRelation42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (371279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((371279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((13537/62500),(259293/1000000)), ((139213/1000000),(155671/1000000)), ((826933/1000000),(105089/125000)), ((803189/1000000),(829219/1000000)), ((803189/1000000),(829219/1000000)), ((803189/1000000),(173287/200000)), ((34569/62500),(18331/31250)), ((1361/8000),(197391/1000000)), ((128751/250000),(582923/1000000)), ((95973/200000),(512747/1000000)), ((123321/125000),1), ((134293/500000),(312307/1000000)), ((139213/1000000),(34313/100000)), ((465581/500000),1)]

def box0 : Box := [((6883/40000),(259293/1000000)), ((132933/1000000),(158011/500000)), ((38001/50000),(849671/1000000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(849671/1000000)), ((371701/500000),(108959/125000)), ((192547/500000),(24027/40000)), ((36737/250000),(172331/500000)), ((350119/1000000),(125061/200000)), ((393959/1000000),(591673/1000000)), ((921003/1000000),1), ((246363/1000000),(492909/1000000)), ((12511/100000),(441961/1000000)), ((888083/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(6883/40000)⟩, ⟨1,1,false,(158011/500000)⟩, ⟨2,1,true,(132933/1000000)⟩, ⟨3,11,true,(246363/1000000)⟩, ⟨4,2,true,(373107/500000)⟩, ⟨4,3,true,(795613/1000000)⟩, ⟨5,2,true,(38001/50000)⟩, ⟨6,0,false,(259293/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6883/40000),(259293/1000000)), ((132933/1000000),(155671/1000000)), ((826933/1000000),(16917/20000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(829219/1000000)), ((392227/500000),(108959/125000)), ((192547/500000),(24027/40000)), ((36737/250000),(172331/500000)), ((350119/1000000),(125061/200000)), ((393959/1000000),(591673/1000000)), ((921003/1000000),1), ((246363/1000000),(492909/1000000)), ((132933/1000000),(17059/40000)), ((888083/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(392227/500000)⟩, ⟨7,12,true,(132933/1000000)⟩, ⟨8,1,false,(230341/1000000)⟩, ⟨9,1,false,(155671/1000000)⟩, ⟨9,2,true,(826933/1000000)⟩, ⟨10,4,false,(829219/1000000)⟩, ⟨11,12,false,(17059/40000)⟩, ⟨12,2,false,(16917/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6883/40000),(259293/1000000)), ((132933/1000000),(155671/1000000)), ((826933/1000000),(16917/20000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(829219/1000000)), ((392227/500000),(173287/200000)), ((192547/500000),(24027/40000)), ((155619/1000000),(172331/500000)), ((350119/1000000),(125061/200000)), ((393959/1000000),(591673/1000000)), ((123321/125000),1), ((246363/1000000),(312307/1000000)), ((132933/1000000),(397757/1000000)), ((465581/500000),1)]
def cutGroup2 : List Cut := [⟨12,10,true,(123321/125000)⟩, ⟨12,11,false,(312307/1000000)⟩, ⟨13,12,false,(425677/1000000)⟩, ⟨14,13,true,(900993/1000000)⟩, ⟨15,5,false,(173287/200000)⟩, ⟨15,12,false,(397757/1000000)⟩, ⟨15,13,true,(465581/500000)⟩, ⟨16,7,true,(155619/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((99197/500000),(259293/1000000)), ((132933/1000000),(155671/1000000)), ((826933/1000000),(16917/20000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(829219/1000000)), ((392227/500000),(173287/200000)), ((510991/1000000),(18331/31250)), ((155619/1000000),(119357/500000)), ((128751/250000),(125061/200000)), ((407951/1000000),(591673/1000000)), ((123321/125000),1), ((246363/1000000),(312307/1000000)), ((132933/1000000),(34313/100000)), ((465581/500000),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(119357/500000)⟩, ⟨18,12,false,(34313/100000)⟩, ⟨19,6,true,(12037/25000)⟩, ⟨20,6,false,(18331/31250)⟩, ⟨21,6,true,(510991/1000000)⟩, ⟨22,0,true,(99197/500000)⟩, ⟨22,8,true,(128751/250000)⟩, ⟨22,9,true,(407951/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((99197/500000),(259293/1000000)), ((132933/1000000),(155671/1000000)), ((826933/1000000),(16917/20000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(829219/1000000)), ((392227/500000),(173287/200000)), ((130803/250000),(18331/31250)), ((1361/8000),(9109/40000)), ((128751/250000),(293417/500000)), ((467299/1000000),(28089/50000)), ((123321/125000),1), ((246363/1000000),(312307/1000000)), ((132933/1000000),(34313/100000)), ((465581/500000),1)]
def cutGroup4 : List Cut := [⟨23,9,true,(467299/1000000)⟩, ⟨24,9,false,(70761/125000)⟩, ⟨25,8,false,(12021/20000)⟩, ⟨26,8,false,(293417/500000)⟩, ⟨27,9,false,(28089/50000)⟩, ⟨28,7,false,(9109/40000)⟩, ⟨29,7,true,(1361/8000)⟩, ⟨30,6,true,(130803/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((99197/500000),(259293/1000000)), ((132933/1000000),(155671/1000000)), ((826933/1000000),(16917/20000)), ((795613/1000000),(849671/1000000)), ((371701/500000),(829219/1000000)), ((795613/1000000),(173287/200000)), ((34569/62500),(18331/31250)), ((1361/8000),(197391/1000000)), ((128751/250000),(582923/1000000)), ((95973/200000),(512747/1000000)), ((123321/125000),1), ((10633/40000),(312307/1000000)), ((132933/1000000),(34313/100000)), ((465581/500000),1)]
def cutGroup5 : List Cut := [⟨30,7,false,(25943/125000)⟩, ⟨31,9,false,(512747/1000000)⟩, ⟨32,7,false,(197391/1000000)⟩, ⟨32,11,true,(10633/40000)⟩, ⟨33,9,true,(95973/200000)⟩, ⟨34,8,false,(582923/1000000)⟩, ⟨35,6,true,(34569/62500)⟩, ⟨36,5,true,(795613/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((13537/62500),(259293/1000000)), ((139213/1000000),(155671/1000000)), ((826933/1000000),(105089/125000)), ((803189/1000000),(829219/1000000)), ((803189/1000000),(829219/1000000)), ((795807/1000000),(173287/200000)), ((34569/62500),(18331/31250)), ((1361/8000),(197391/1000000)), ((128751/250000),(582923/1000000)), ((95973/200000),(512747/1000000)), ((123321/125000),1), ((10633/40000),(312307/1000000)), ((139213/1000000),(34313/100000)), ((465581/500000),1)]
def cutGroup6 : List Cut := [⟨37,2,false,(105089/125000)⟩, ⟨37,3,true,(803189/1000000)⟩, ⟨38,12,true,(139213/1000000)⟩, ⟨39,1,true,(139213/1000000)⟩, ⟨39,5,true,(795807/1000000)⟩, ⟨40,3,false,(829219/1000000)⟩, ⟨40,4,true,(803189/1000000)⟩, ⟨41,0,true,(13537/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨41,11,true,(134293/500000)⟩, ⟨42,5,true,(803189/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_false p hbox hs hstate72


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmmpmm
