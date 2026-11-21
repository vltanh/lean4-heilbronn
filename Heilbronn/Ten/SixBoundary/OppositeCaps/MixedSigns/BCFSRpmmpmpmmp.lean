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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmm

/-! The scalar contradiction of the BC/FS route Rpmmpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmmp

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

def facts : List SFact := [Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-86538321633/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-77297717129/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((56342363/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-35553617123/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-151167829831/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27233777631/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-241434137709/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((936352768327/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1879522145081/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (7,0,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨256, false, (7903283916643/25100000000000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (24442662308719/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (35553617123/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (29745270611299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (90802948377/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (7903283916643/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((7903283916643/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (24442662308719/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((24442662308719/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (50392881/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((50392881/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (125185109880963/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((125185109880963/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97100463/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97100463/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (35553617123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-35553617123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (29745270611299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-29745270611299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (90802948377/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-90802948377/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmm.Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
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
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 1 6 7 9
def clause : Clause := [[(1,[167, 249]), (-1,[679, 124]), (-1,[179, 246]), (-1,[169, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (1,[123, 346]), (-1,[236, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(-1,[135]), (-1,[136]), (1,[356]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(-1,[23, 56]), (-1,[25, 36]), (1,[26, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 62, 71, 66, 20], ⟨24, true, (193459/1000000)⟩⟩, ⟨.polynomial 1, [66, 56, 64, 60, 16], ⟨36, true, (10921/100000)⟩⟩, ⟨.polynomial 2, [68, 42, 0, 45, 21], ⟨346, true, (181253/1000000)⟩⟩, ⟨.polynomial 3, [68, 43, 1, 44, 5], ⟨13, true, (64261/200000)⟩⟩, ⟨.polynomial 4, [47, 42, 46, 44, 8], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 5, [70, 52, 63, 59, 28], ⟨357, true, (218363/1000000)⟩⟩, ⟨.polynomial 6, [66, 53, 64, 54, 29], ⟨157, true, (61127/500000)⟩⟩, ⟨.polynomial 7, [70, 41, 64, 49, 24], ⟨358, true, (24773/250000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (24773/250000)⟩, ⟨157, true, (61127/500000)⟩, ⟨357, true, (218363/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨13, true, (64261/200000)⟩, ⟨346, true, (181253/1000000)⟩, ⟨36, true, (10921/100000)⟩, ⟨24, true, (193459/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 72, 43, 80, 55, 74, 28], ⟨247, true, (3993/31250)⟩⟩, ⟨.polynomial 9, [49, 66, 47, 69, 4, 68, 29], ⟨168, true, (73057/500000)⟩⟩, ⟨.polynomial 10, [61, 65, 46, 78, 59, 67, 27], ⟨256, true, (16001/125000)⟩⟩, ⟨.polynomial 11, [52, 66, 41, 74, 51, 68, 24], ⟨356, true, (44297/200000)⟩⟩, ⟨.polynomial 11, [53, 67, 42, 75, 52, 69, 14], ⟨18, true, (387509/1000000)⟩⟩, ⟨.polynomial 12, [3, 12, 68, 63, 0, 62, 22], ⟨16, true, (95007/500000)⟩⟩, ⟨.polynomial 12, [4, 13, 69, 64, 1, 63, 28], ⟨248, true, (18793/62500)⟩⟩, ⟨.polynomial 13, [55, 0, 53, 65, 10, 64, 27], ⟨168, true, (31701/200000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (31701/200000)⟩, ⟨248, true, (18793/62500)⟩, ⟨16, true, (95007/500000)⟩, ⟨18, true, (387509/1000000)⟩, ⟨356, true, (44297/200000)⟩, ⟨256, true, (16001/125000)⟩, ⟨168, true, (73057/500000)⟩, ⟨247, true, (3993/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [40, 66, 41, 65, 42, 7, 24], ⟨167, true, (93137/1000000)⟩⟩, ⟨.polynomial 15, [15, 64, 56, 88, 81, 6, 28], ⟨67, true, (95377/1000000)⟩⟩, ⟨.polynomial 16, [80, 63, 52, 87, 75, 67, 24], ⟨48, true, (314851/1000000)⟩⟩, ⟨.polynomial 16, [81, 64, 53, 88, 76, 68, 36], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 17, [19, 60, 69, 16, 89, 63, 30], ⟨46, true, (41279/250000)⟩⟩, ⟨.polynomial 18, [0, 16, 76, 64, 2, 61, 40], ⟨468, true, (89383/500000)⟩⟩, ⟨.polynomial 19, [81, 17, 77, 63, 79, 62, 41], ⟨568, true, (52473/200000)⟩⟩, ⟨.polynomial 20, [94, 62, 70, 21, 81, 76, 25], ⟨27, true, (105723/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (105723/1000000)⟩, ⟨568, true, (52473/200000)⟩, ⟨468, true, (89383/500000)⟩, ⟨46, true, (41279/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨48, true, (314851/1000000)⟩, ⟨67, true, (95377/1000000)⟩, ⟨167, true, (93137/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [96, 60, 89, 73, 95, 21, 35], ⟨46, true, (84687/500000)⟩⟩, ⟨.polynomial 22, [17, 7, 82, 64, 88, 53, 45], ⟨678, true, (11989/125000)⟩⟩, ⟨.polynomial 23, [98, 3, 80, 81, 97, 64, 46], ⟨268, true, (26741/250000)⟩⟩, ⟨.polynomial 24, [3, 85, 74], ⟨25, true, (291723/1000000)⟩⟩, ⟨.polynomial 25, [26, 10, 67], ⟨37, true, (297587/1000000)⟩⟩, ⟨.polynomial 26, [4, 84, 7], ⟨48, true, (22057/50000)⟩⟩, ⟨.polynomial 27, [88, 12, 58], ⟨56, true, (281377/1000000)⟩⟩, ⟨.polynomial 28, [17, 86, 15], ⟨18, true, (441519/1000000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (441519/1000000)⟩, ⟨56, true, (281377/1000000)⟩, ⟨48, true, (22057/50000)⟩, ⟨37, true, (297587/1000000)⟩, ⟨25, true, (291723/1000000)⟩, ⟨268, true, (26741/250000)⟩, ⟨678, true, (11989/125000)⟩, ⟨46, true, (84687/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [85, 81, 29], ⟨234, true, (46913/125000)⟩⟩, ⟨.polynomial 30, [13, 6, 10], ⟨258, true, (125247/250000)⟩⟩, ⟨.polynomial 31, [1], ⟨123, true, (46913/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 82, 93, 11, 92, 1], ⟨578, true, (111413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 24, 5, 34, 6, 78, 70], ⟨468, true, (45243/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [57, 31, 95, 8, 109, 9], ⟨27, true, (108913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 78, 24, 36, 100, 82, 75], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [56, 2, 94, 14, 57, 40], ⟨146, false, (659989/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨27, true, (108913/1000000)⟩, ⟨468, true, (45243/250000)⟩, ⟨578, true, (111413/500000)⟩, ⟨123, true, (46913/125000)⟩, ⟨258, true, (125247/250000)⟩, ⟨234, true, (46913/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨27, true, (108913/1000000)⟩, ⟨468, true, (45243/250000)⟩, ⟨578, true, (111413/500000)⟩, ⟨123, true, (46913/125000)⟩, ⟨234, true, (46913/125000)⟩, ⟨18, true, (441519/1000000)⟩, ⟨56, true, (281377/1000000)⟩, ⟨37, true, (297587/1000000)⟩, ⟨25, true, (291723/1000000)⟩, ⟨268, true, (26741/250000)⟩, ⟨678, true, (11989/125000)⟩, ⟨46, true, (84687/500000)⟩, ⟨568, true, (52473/200000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (93137/1000000)⟩, ⟨16, true, (95007/500000)⟩, ⟨356, true, (44297/200000)⟩, ⟨358, true, (24773/250000)⟩, ⟨157, true, (61127/500000)⟩, ⟨346, true, (181253/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (24442662308719/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨127, true, (35553617123/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (90802948377/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨29, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 23, 26, 28, 32, 33, 37, 40, 43, 45, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 92, 94, 95, 96, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [31, 14, 63, 8, 70, 69], ⟨36, true, (1711/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [32, 15, 64, 9, 76, 63, 62], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [31, 23, 61, 0, 12, 72, 70], ⟨56, true, (13697/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 24, 62, 1, 5, 12, 70], ⟨67, true, (63099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [33, 25, 63, 2, 9, 64], ⟨126, true, (184941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [32, 57, 0, 3, 11, 60], ⟨346, true, (184941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [32, 9, 17, 65, 64, 54, 10], ⟨567, true, (111293/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 27, 64, 65, 66, 8, 52], ⟨467, true, (130133/1000000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (130133/1000000)⟩, ⟨567, true, (111293/1000000)⟩, ⟨346, true, (184941/1000000)⟩, ⟨126, true, (184941/1000000)⟩, ⟨67, true, (63099/500000)⟩, ⟨56, true, (13697/40000)⟩, ⟨236, true, (26531/200000)⟩, ⟨36, true, (1711/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 24, 0, 52, 54, 50, 49], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [31, 49, 0, 2, 19, 82, 81], ⟨27, true, (125687/1000000)⟩⟩, ⟨.polynomial 32, [61, 3], ⟨35, true, (711143/1000000)⟩⟩, ⟨.polynomial 33, [4, 23], ⟨58, true, (142811/200000)⟩⟩, ⟨.polynomial 34, [2, 77, 70], ⟨25, true, (311687/1000000)⟩⟩, ⟨.polynomial 35, [49, 12, 10], ⟨356, false, (212283/500000)⟩⟩, ⟨.polynomial 36, [13, 31, 66], ⟨13, true, (196259/500000)⟩⟩, ⟨.polynomial 37, [14, 11, 66], ⟨37, true, (164351/500000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (164351/500000)⟩, ⟨13, true, (196259/500000)⟩, ⟨356, false, (212283/500000)⟩, ⟨25, true, (311687/1000000)⟩, ⟨58, true, (142811/200000)⟩, ⟨35, true, (711143/1000000)⟩, ⟨27, true, (125687/1000000)⟩, ⟨579, true, (119209/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [29, 79, 19], ⟨48, true, (221673/500000)⟩⟩, ⟨.polynomial 39, [49, 82, 10], ⟨67, false, (282613/1000000)⟩⟩, ⟨.polynomial 40, [49, 15, 81], ⟨568, false, (44107/100000)⟩⟩, ⟨.polynomial 41, [17, 78, 13], ⟨234, true, (102649/250000)⟩⟩, ⟨.polynomial 42, [18, 35, 38], ⟨235, true, (485799/1000000)⟩⟩, ⟨.polynomial 43, [19, 16, 73], ⟨123, true, (102649/250000)⟩⟩, ⟨.polynomial 44, [81, 33, 25], ⟨248, true, (47617/125000)⟩⟩, ⟨.polynomial 0, [98, 91, 10, 94, 59], ⟨24, true, (212657/1000000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (212657/1000000)⟩, ⟨248, true, (47617/125000)⟩, ⟨123, true, (102649/250000)⟩, ⟨235, true, (485799/1000000)⟩, ⟨234, true, (102649/250000)⟩, ⟨568, false, (44107/100000)⟩, ⟨67, false, (282613/1000000)⟩, ⟨48, true, (221673/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (212657/1000000)⟩, ⟨248, true, (47617/125000)⟩, ⟨123, true, (102649/250000)⟩, ⟨235, true, (485799/1000000)⟩, ⟨234, true, (102649/250000)⟩, ⟨568, false, (44107/100000)⟩, ⟨67, false, (282613/1000000)⟩, ⟨48, true, (221673/500000)⟩, ⟨37, true, (164351/500000)⟩, ⟨13, true, (196259/500000)⟩, ⟨356, false, (212283/500000)⟩, ⟨25, true, (311687/1000000)⟩, ⟨58, true, (142811/200000)⟩, ⟨35, true, (711143/1000000)⟩, ⟨67, true, (63099/500000)⟩, ⟨56, true, (13697/40000)⟩, ⟨236, true, (26531/200000)⟩, ⟨456, true, (18177/125000)⟩, ⟨18, true, (441519/1000000)⟩, ⟨356, true, (44297/200000)⟩, ⟨358, true, (24773/250000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (24442662308719/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (90802948377/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 25, 31, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [66, 58, 11, 8, 34], ⟨27, true, (31689/250000)⟩⟩, ⟨.polynomial 46, [3, 54, 17, 55, 28], ⟨126, true, (94957/500000)⟩⟩, ⟨.polynomial 47, [6, 49, 18, 52, 27], ⟨346, true, (94957/500000)⟩⟩, ⟨.polynomial 48, [51, 48, 23, 50, 13], ⟨138, true, (20961/125000)⟩⟩, ⟨.polynomial 49, [19, 49, 60, 23, 9], ⟨36, true, (1189/10000)⟩⟩, ⟨.polynomial 7, [67, 47, 17, 54, 36], ⟨358, true, (101569/1000000)⟩⟩, ⟨.polynomial 9, [53, 18, 51, 65, 2, 21, 40], ⟨168, true, (32109/200000)⟩⟩, ⟨.polynomial 11, [55, 63, 47, 69, 54, 19, 35], ⟨356, true, (111981/500000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (111981/500000)⟩, ⟨168, true, (32109/200000)⟩, ⟨358, true, (101569/1000000)⟩, ⟨36, true, (1189/10000)⟩, ⟨138, true, (20961/125000)⟩, ⟨346, true, (94957/500000)⟩, ⟨126, true, (94957/500000)⟩, ⟨27, true, (31689/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [1, 8, 64, 62, 26, 61, 32], ⟨16, true, (8261/40000)⟩⟩, ⟨.polynomial 13, [56, 10, 54, 63, 5, 62, 36], ⟨168, true, (5309/31250)⟩⟩, ⟨.polynomial 50, [61, 74, 71, 26, 23, 63, 45], ⟨256, true, (140611/1000000)⟩⟩, ⟨.polynomial 17, [11, 58, 64, 20, 75, 61, 36], ⟨46, true, (2779/15625)⟩⟩, ⟨.polynomial 18, [0, 8, 68, 62, 19, 59, 45], ⟨468, true, (100121/500000)⟩⟩, ⟨.polynomial 19, [28, 9, 69, 61, 25, 60, 46], ⟨568, true, (28153/100000)⟩⟩, ⟨.polynomial 21, [80, 31, 27, 67, 25, 11, 40], ⟨46, true, (184403/1000000)⟩⟩, ⟨.polynomial 23, [81, 1, 18, 71, 26, 60, 49], ⟨268, true, (14311/125000)⟩⟩]
def state9 : List Endpoint := [⟨268, true, (14311/125000)⟩, ⟨46, true, (184403/1000000)⟩, ⟨568, true, (28153/100000)⟩, ⟨468, true, (100121/500000)⟩, ⟨46, true, (2779/15625)⟩, ⟨256, true, (140611/1000000)⟩, ⟨168, true, (5309/31250)⟩, ⟨16, true, (8261/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [15, 74, 68], ⟨25, true, (78189/250000)⟩⟩, ⟨.polynomial 25, [12, 31, 63], ⟨37, true, (169049/500000)⟩⟩, ⟨.polynomial 26, [3, 74, 5], ⟨48, true, (95529/200000)⟩⟩, ⟨.polynomial 51, [34, 75, 5], ⟨58, true, (143391/200000)⟩⟩, ⟨.polynomial 29, [36, 73, 17], ⟨234, true, (415569/1000000)⟩⟩, ⟨.polynomial 52, [37, 10, 13], ⟨235, true, (124307/250000)⟩⟩, ⟨.polynomial 53, [38, 20, 69], ⟨123, true, (415569/1000000)⟩⟩, ⟨.polynomial 54, [76, 7, 10], ⟨248, true, (40773/100000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (40773/100000)⟩, ⟨123, true, (415569/1000000)⟩, ⟨235, true, (124307/250000)⟩, ⟨234, true, (415569/1000000)⟩, ⟨58, true, (143391/200000)⟩, ⟨48, true, (95529/200000)⟩, ⟨37, true, (169049/500000)⟩, ⟨25, true, (78189/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [13, 8, 10], ⟨258, true, (536629/1000000)⟩⟩, ⟨.polynomial 55, [16, 31], ⟨17, true, (14947/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 78, 84, 25, 39, 4], ⟨357, true, (112661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 79, 85, 26, 7, 2], ⟨578, true, (233753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [62, 1, 86, 10, 94, 11], ⟨27, true, (130509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [63, 2, 87, 11, 63], ⟨357, false, (445397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 77, 21, 25, 93, 80], ⟨346, true, (1909/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [63, 72, 5, 91, 95, 84, 29], ⟨267, true, (104969/1000000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (104969/1000000)⟩, ⟨346, true, (1909/10000)⟩, ⟨357, false, (445397/1000000)⟩, ⟨27, true, (130509/1000000)⟩, ⟨578, true, (233753/1000000)⟩, ⟨357, true, (112661/500000)⟩, ⟨17, true, (14947/100000)⟩, ⟨258, true, (536629/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 18, 88, 47, 98, 10, 87], ⟨236, true, (13589/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [62, 19, 89, 48, 67, 27], ⟨356, false, (401389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 3, 87, 1, 5, 16, 94], ⟨67, true, (69193/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [62, 4, 88, 2, 12, 89], ⟨126, true, (38767/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [61, 83, 0, 3, 15, 86], ⟨346, true, (38767/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 24, 21, 90, 20, 98, 17], ⟨56, true, (175477/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [62, 25, 22, 91, 90, 81, 10], ⟨567, true, (112833/1000000)⟩⟩, ⟨.polynomial 32, [85, 0], ⟨35, true, (712683/1000000)⟩⟩]
def state12 : List Endpoint := [⟨35, true, (712683/1000000)⟩, ⟨567, true, (112833/1000000)⟩, ⟨56, true, (175477/500000)⟩, ⟨346, true, (38767/200000)⟩, ⟨126, true, (38767/200000)⟩, ⟨67, true, (69193/500000)⟩, ⟨356, false, (401389/1000000)⟩, ⟨236, true, (13589/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨35, true, (712683/1000000)⟩, ⟨567, true, (112833/1000000)⟩, ⟨56, true, (175477/500000)⟩, ⟨346, true, (38767/200000)⟩, ⟨126, true, (38767/200000)⟩, ⟨67, true, (69193/500000)⟩, ⟨356, false, (401389/1000000)⟩, ⟨236, true, (13589/100000)⟩, ⟨267, true, (104969/1000000)⟩, ⟨357, false, (445397/1000000)⟩, ⟨27, true, (130509/1000000)⟩, ⟨248, true, (40773/100000)⟩, ⟨48, true, (95529/200000)⟩, ⟨268, true, (14311/125000)⟩, ⟨46, true, (184403/1000000)⟩, ⟨568, true, (28153/100000)⟩, ⟨256, true, (140611/1000000)⟩, ⟨168, true, (5309/31250)⟩, ⟨356, true, (111981/500000)⟩, ⟨358, true, (101569/1000000)⟩, ⟨36, true, (1189/10000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (24442662308719/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 16, 21, 24, 25, 26, 29, 30, 32, 34, 35, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [10, 59, 53], ⟨25, true, (316509/1000000)⟩⟩, ⟨.polynomial 37, [21, 6, 48], ⟨37, true, (175143/500000)⟩⟩, ⟨.polynomial 39, [33, 61, 3], ⟨67, false, (281073/1000000)⟩⟩, ⟨.polynomial 40, [5, 60, 18], ⟨58, true, (181371/250000)⟩⟩, ⟨.polynomial 40, [34, 6, 61], ⟨568, false, (432541/1000000)⟩⟩, ⟨.polynomial 41, [12, 59, 8], ⟨234, true, (16909/40000)⟩⟩, ⟨.polynomial 42, [13, 22, 24], ⟨235, true, (500463/1000000)⟩⟩, ⟨.polynomial 43, [14, 11, 55], ⟨123, true, (16909/40000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (16909/40000)⟩, ⟨235, true, (500463/1000000)⟩, ⟨234, true, (16909/40000)⟩, ⟨568, false, (432541/1000000)⟩, ⟨58, true, (181371/250000)⟩, ⟨67, false, (281073/1000000)⟩, ⟨37, true, (175143/500000)⟩, ⟨25, true, (316509/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 56, [15, 16, 55], ⟨237, true, (333859/1000000)⟩⟩, ⟨.polynomial 46, [1, 63, 16, 64, 37], ⟨126, true, (48711/250000)⟩⟩, ⟨.polynomial 47, [4, 58, 17, 61, 36], ⟨346, true, (48711/250000)⟩⟩, ⟨.polynomial 48, [60, 57, 30, 59, 17], ⟨138, true, (35589/200000)⟩⟩, ⟨.polynomial 49, [14, 58, 69, 30, 7], ⟨36, true, (123611/1000000)⟩⟩, ⟨.polynomial 57, [15, 30, 70, 54, 8], ⟨16, true, (43549/200000)⟩⟩, ⟨.polynomial 58, [12, 67, 73, 5, 23], ⟨27, true, (142851/1000000)⟩⟩, ⟨.polynomial 7, [77, 58, 11, 65, 47], ⟨358, true, (102981/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (102981/1000000)⟩, ⟨27, true, (142851/1000000)⟩, ⟨16, true, (43549/200000)⟩, ⟨36, true, (123611/1000000)⟩, ⟨138, true, (35589/200000)⟩, ⟨346, true, (48711/250000)⟩, ⟨126, true, (48711/250000)⟩, ⟨237, true, (333859/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [65, 73, 57, 78, 64, 12, 45], ⟨356, true, (225373/1000000)⟩⟩, ⟨.polynomial 13, [65, 28, 63, 72, 5, 71, 45], ⟨168, true, (43777/250000)⟩⟩, ⟨.polynomial 16, [79, 31, 61, 82, 14, 72, 50], ⟨256, true, (143509/1000000)⟩⟩, ⟨.polynomial 18, [33, 7, 76, 70, 31, 67, 53], ⟨468, true, (52401/250000)⟩⟩, ⟨.polynomial 19, [22, 8, 77, 69, 16, 68, 54], ⟨568, true, (290761/1000000)⟩⟩, ⟨.polynomial 19, [23, 9, 78, 70, 17, 69, 16], ⟨13, true, (443657/1000000)⟩⟩, ⟨.polynomial 21, [88, 43, 22, 76, 21, 11, 49], ⟨46, true, (93941/500000)⟩⟩, ⟨.polynomial 23, [89, 2, 16, 80, 22, 69, 58], ⟨268, true, (23507/200000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (23507/200000)⟩, ⟨46, true, (93941/500000)⟩, ⟨13, true, (443657/1000000)⟩, ⟨568, true, (290761/1000000)⟩, ⟨468, true, (52401/250000)⟩, ⟨256, true, (143509/1000000)⟩, ⟨168, true, (43777/250000)⟩, ⟨356, true, (225373/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [9, 83, 77], ⟨25, true, (328851/1000000)⟩⟩, ⟨.polynomial 59, [60, 3, 74], ⟨15, true, (233607/1000000)⟩⟩, ⟨.polynomial 25, [13, 31, 73], ⟨37, true, (354997/1000000)⟩⟩, ⟨.polynomial 26, [4, 84, 7], ⟨48, true, (245243/500000)⟩⟩, ⟨.polynomial 51, [30, 85, 7], ⟨58, true, (146943/200000)⟩⟩, ⟨.polynomial 28, [15, 86, 11], ⟨18, true, (485853/1000000)⟩⟩, ⟨.polynomial 29, [37, 84, 19], ⟨234, true, (211867/500000)⟩⟩, ⟨.polynomial 52, [38, 12, 14], ⟨235, true, (126193/250000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (126193/250000)⟩, ⟨234, true, (211867/500000)⟩, ⟨18, true, (485853/1000000)⟩, ⟨58, true, (146943/200000)⟩, ⟨48, true, (245243/500000)⟩, ⟨37, true, (354997/1000000)⟩, ⟨15, true, (233607/1000000)⟩, ⟨25, true, (328851/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [39, 22, 80], ⟨123, true, (211867/500000)⟩⟩, ⟨.polynomial 30, [14, 9, 12], ⟨258, true, (110361/200000)⟩⟩, ⟨.polynomial 55, [20, 31], ⟨17, true, (78959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 88, 94, 20, 35, 3], ⟨357, true, (28377/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 89, 95, 21, 7, 2], ⟨578, true, (119947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [72, 1, 96, 10, 103, 12], ⟨27, true, (71529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [73, 2, 97, 11, 73], ⟨357, false, (214249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [73, 87, 25, 26, 102, 90], ⟨346, true, (195589/1000000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (195589/1000000)⟩, ⟨357, false, (214249/500000)⟩, ⟨27, true, (71529/500000)⟩, ⟨578, true, (119947/500000)⟩, ⟨357, true, (28377/125000)⟩, ⟨17, true, (78959/500000)⟩, ⟨258, true, (110361/200000)⟩, ⟨123, true, (211867/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (195589/1000000)⟩, ⟨357, false, (214249/500000)⟩, ⟨27, true, (71529/500000)⟩, ⟨578, true, (119947/500000)⟩, ⟨17, true, (78959/500000)⟩, ⟨123, true, (211867/500000)⟩, ⟨235, true, (126193/250000)⟩, ⟨234, true, (211867/500000)⟩, ⟨18, true, (485853/1000000)⟩, ⟨58, true, (146943/200000)⟩, ⟨48, true, (245243/500000)⟩, ⟨37, true, (354997/1000000)⟩, ⟨15, true, (233607/1000000)⟩, ⟨25, true, (328851/1000000)⟩, ⟨268, true, (23507/200000)⟩, ⟨46, true, (93941/500000)⟩, ⟨568, true, (290761/1000000)⟩, ⟨468, true, (52401/250000)⟩, ⟨256, true, (143509/1000000)⟩, ⟨168, true, (43777/250000)⟩, ⟨356, true, (225373/1000000)⟩, ⟨358, true, (102981/1000000)⟩, ⟨36, true, (123611/1000000)⟩, ⟨126, true, (48711/250000)⟩, ⟨56, true, (175477/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (24442662308719/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 30, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [37, 46, 4, 64, 67, 58, 23], ⟨267, true, (52789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [35, 17, 62, 25, 13, 9], ⟨16, true, (8773/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 18, 63, 26, 71, 8, 62], ⟨236, true, (13669/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [37, 19, 64, 27, 42, 24], ⟨356, false, (195653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [36, 4, 62, 1, 6, 15, 68], ⟨67, true, (144753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [37, 5, 63, 2, 10, 64], ⟨126, true, (97891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [36, 58, 0, 3, 13, 61], ⟨346, true, (97891/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [36, 24, 21, 65, 20, 72, 16], ⟨56, true, (359047/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (359047/1000000)⟩, ⟨346, true, (97891/500000)⟩, ⟨126, true, (97891/500000)⟩, ⟨67, true, (144753/1000000)⟩, ⟨356, false, (195653/500000)⟩, ⟨236, true, (13669/100000)⟩, ⟨16, true, (8773/40000)⟩, ⟨267, true, (52789/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [37, 25, 22, 66, 65, 56, 11], ⟨567, true, (113699/1000000)⟩⟩, ⟨.polynomial 34, [11, 72, 66], ⟨25, true, (164529/500000)⟩⟩, ⟨.polynomial 37, [32, 5, 61], ⟨37, true, (90341/250000)⟩⟩, ⟨.polynomial 39, [46, 74, 2], ⟨67, false, (280207/1000000)⟩⟩, ⟨.polynomial 40, [4, 73, 28], ⟨58, true, (92851/125000)⟩⟩, ⟨.polynomial 40, [47, 5, 74], ⟨568, false, (6632/15625)⟩⟩, ⟨.polynomial 60, [12, 75, 33], ⟨18, true, (487433/1000000)⟩⟩, ⟨.polynomial 41, [12, 73, 8], ⟨234, true, (6648/15625)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (6648/15625)⟩, ⟨18, true, (487433/1000000)⟩, ⟨568, false, (6632/15625)⟩, ⟨58, true, (92851/125000)⟩, ⟨67, false, (280207/1000000)⟩, ⟨37, true, (90341/250000)⟩, ⟨25, true, (164529/500000)⟩, ⟨567, true, (113699/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [13, 34, 36], ⟨235, true, (126393/250000)⟩⟩, ⟨.polynomial 56, [14, 16, 68], ⟨237, true, (83817/250000)⟩⟩, ⟨.polynomial 61, [87, 5, 8, 84, 57], ⟨28, true, (119481/1000000)⟩⟩, ⟨.polynomial 47, [3, 71, 16, 74, 49], ⟨346, true, (196027/1000000)⟩⟩, ⟨.polynomial 48, [73, 70, 41, 72, 16], ⟨138, true, (91433/500000)⟩⟩, ⟨.polynomial 49, [13, 71, 82, 41, 7], ⟨36, true, (128051/1000000)⟩⟩, ⟨.polynomial 57, [14, 41, 83, 67, 8], ⟨16, true, (14347/62500)⟩⟩, ⟨.polynomial 58, [12, 80, 86, 5, 24], ⟨27, true, (30239/200000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (30239/200000)⟩, ⟨16, true, (14347/62500)⟩, ⟨36, true, (128051/1000000)⟩, ⟨138, true, (91433/500000)⟩, ⟨346, true, (196027/1000000)⟩, ⟨28, true, (119481/1000000)⟩, ⟨237, true, (83817/250000)⟩, ⟨235, true, (126393/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (30239/200000)⟩, ⟨16, true, (14347/62500)⟩, ⟨36, true, (128051/1000000)⟩, ⟨138, true, (91433/500000)⟩, ⟨346, true, (196027/1000000)⟩, ⟨28, true, (119481/1000000)⟩, ⟨235, true, (126393/250000)⟩, ⟨18, true, (487433/1000000)⟩, ⟨568, false, (6632/15625)⟩, ⟨58, true, (92851/125000)⟩, ⟨67, false, (280207/1000000)⟩, ⟨25, true, (164529/500000)⟩, ⟨567, true, (113699/1000000)⟩, ⟨56, true, (359047/1000000)⟩, ⟨67, true, (144753/1000000)⟩, ⟨236, true, (13669/100000)⟩, ⟨48, true, (245243/500000)⟩, ⟨15, true, (233607/1000000)⟩, ⟨268, true, (23507/200000)⟩, ⟨46, true, (93941/500000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 16, 19, 21, 34, 36, 38, 39, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [58, 40, 9, 46, 29], ⟨358, true, (105121/1000000)⟩⟩, ⟨.polynomial 62, [48, 14, 45, 58, 5, 18, 33], ⟨146, true, (87747/250000)⟩⟩, ⟨.polynomial 9, [46, 11, 44, 19, 5, 15, 34], ⟨168, true, (178511/1000000)⟩⟩, ⟨.polynomial 63, [54, 56, 1, 8, 53, 10, 32], ⟨126, true, (197041/1000000)⟩⟩, ⟨.polynomial 11, [49, 57, 42, 62, 48, 13, 31], ⟨356, true, (227513/1000000)⟩⟩, ⟨.polynomial 16, [62, 23, 45, 64, 14, 55, 34], ⟨256, true, (73389/500000)⟩⟩, ⟨.polynomial 18, [25, 9, 59, 53, 22, 50, 37], ⟨468, true, (26719/125000)⟩⟩, ⟨.polynomial 19, [20, 10, 60, 52, 16, 51, 38], ⟨568, true, (149031/500000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (149031/500000)⟩, ⟨468, true, (26719/125000)⟩, ⟨256, true, (73389/500000)⟩, ⟨356, true, (227513/1000000)⟩, ⟨126, true, (197041/1000000)⟩, ⟨168, true, (178511/1000000)⟩, ⟨146, true, (87747/250000)⟩, ⟨358, true, (105121/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [21, 11, 61, 53, 17, 52, 16], ⟨13, true, (463467/1000000)⟩⟩, ⟨.polynomial 64, [20, 2, 18, 59, 14, 29, 31], ⟨46, true, (96713/500000)⟩⟩, ⟨.polynomial 23, [71, 2, 16, 63, 21, 52, 42], ⟨268, true, (120183/1000000)⟩⟩, ⟨.polynomial 24, [11, 66, 60], ⟨25, true, (67439/200000)⟩⟩, ⟨.polynomial 65, [14, 2, 16], ⟨34, true, (8086/15625)⟩⟩, ⟨.polynomial 59, [45, 4, 58], ⟨15, true, (253417/1000000)⟩⟩, ⟨.polynomial 66, [16, 27, 9], ⟨35, true, (714611/1000000)⟩⟩, ⟨.polynomial 25, [17, 29, 58], ⟨37, true, (91451/250000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (91451/250000)⟩, ⟨35, true, (714611/1000000)⟩, ⟨15, true, (253417/1000000)⟩, ⟨34, true, (8086/15625)⟩, ⟨25, true, (67439/200000)⟩, ⟨268, true, (120183/1000000)⟩, ⟨46, true, (96713/500000)⟩, ⟨13, true, (463467/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [6, 69, 9], ⟨48, true, (250089/500000)⟩⟩, ⟨.polynomial 51, [45, 70, 9], ⟨56, false, (485433/1000000)⟩⟩, ⟨.polynomial 51, [31, 71, 10], ⟨58, true, (750109/1000000)⟩⟩, ⟨.polynomial 28, [20, 72, 16], ⟨18, true, (501063/1000000)⟩⟩, ⟨.polynomial 52, [35, 14, 15], ⟨235, true, (510981/1000000)⟩⟩, ⟨.polynomial 30, [15, 10, 13], ⟨258, true, (565023/1000000)⟩⟩, ⟨.polynomial 55, [23, 32], ⟨17, true, (41669/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 72, 78, 23, 8, 2], ⟨357, true, (228533/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (228533/1000000)⟩, ⟨17, true, (41669/250000)⟩, ⟨258, true, (565023/1000000)⟩, ⟨235, true, (510981/1000000)⟩, ⟨18, true, (501063/1000000)⟩, ⟨58, true, (750109/1000000)⟩, ⟨56, false, (485433/1000000)⟩, ⟨48, true, (250089/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 73, 79, 24, 5, 2], ⟨578, true, (245229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [57, 1, 80, 9, 57], ⟨357, false, (417691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 70, 27, 28, 13, 73], ⟨346, true, (40079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [58, 71, 28, 29, 12, 72], ⟨356, true, (23/100)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 67, 5, 84, 87, 78, 24], ⟨267, true, (105849/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [11, 41, 43, 84, 86, 49], ⟨457, true, (46603/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [58, 22, 83, 43, 16, 10], ⟨16, true, (14509/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 23, 84, 44, 92, 10, 83], ⟨236, true, (137349/1000000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (137349/1000000)⟩, ⟨16, true, (14509/62500)⟩, ⟨457, true, (46603/500000)⟩, ⟨267, true, (105849/1000000)⟩, ⟨356, true, (23/100)⟩, ⟨346, true, (40079/200000)⟩, ⟨357, false, (417691/1000000)⟩, ⟨578, true, (245229/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [60, 24, 85, 45, 64, 31], ⟨356, false, (190693/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 6, 83, 1, 33, 17, 89], ⟨67, true, (149111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 27, 23, 84, 22, 91, 15], ⟨56, true, (45529/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 28, 24, 85, 84, 5, 10], ⟨567, true, (14311/125000)⟩⟩, ⟨.polynomial 67, [38, 26, 9], ⟨34, true, (32617/62500)⟩⟩, ⟨.polynomial 35, [39, 2, 9], ⟨35, true, (722283/1000000)⟩⟩, ⟨.polynomial 37, [40, 4, 81], ⟨37, true, (185081/500000)⟩⟩, ⟨.polynomial 68, [95, 94, 9], ⟨45, true, (139603/500000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (139603/500000)⟩, ⟨37, true, (185081/500000)⟩, ⟨35, true, (722283/1000000)⟩, ⟨34, true, (32617/62500)⟩, ⟨567, true, (14311/125000)⟩, ⟨56, true, (45529/125000)⟩, ⟨67, true, (149111/1000000)⟩, ⟨356, false, (190693/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (139603/500000)⟩, ⟨37, true, (185081/500000)⟩, ⟨35, true, (722283/1000000)⟩, ⟨34, true, (32617/62500)⟩, ⟨567, true, (14311/125000)⟩, ⟨56, true, (45529/125000)⟩, ⟨67, true, (149111/1000000)⟩, ⟨356, false, (190693/500000)⟩, ⟨236, true, (137349/1000000)⟩, ⟨16, true, (14509/62500)⟩, ⟨267, true, (105849/1000000)⟩, ⟨356, true, (23/100)⟩, ⟨357, false, (417691/1000000)⟩, ⟨56, false, (485433/1000000)⟩, ⟨48, true, (250089/500000)⟩, ⟨15, true, (253417/1000000)⟩, ⟨25, true, (67439/200000)⟩, ⟨268, true, (120183/1000000)⟩, ⟨46, true, (96713/500000)⟩, ⟨568, true, (149031/500000)⟩, ⟨256, true, (73389/500000)⟩, ⟨168, true, (178511/1000000)⟩, ⟨358, true, (105121/1000000)⟩, ⟨36, true, (128051/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 22, 23, 26, 28, 29, 30, 32, 34, 37, 39, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [13, 59, 4], ⟨67, false, (55589/200000)⟩⟩, ⟨.polynomial 40, [6, 58, 20], ⟨58, true, (377647/500000)⟩⟩, ⟨.polynomial 40, [34, 7, 59], ⟨568, false, (419263/1000000)⟩⟩, ⟨.polynomial 60, [12, 60, 24], ⟨18, true, (100731/200000)⟩⟩, ⟨.polynomial 42, [12, 24, 15], ⟨235, true, (514127/1000000)⟩⟩, ⟨.polynomial 56, [13, 15, 52], ⟨237, true, (168099/500000)⟩⟩, ⟨.polynomial 61, [70, 4, 22, 67, 42], ⟨28, true, (121811/1000000)⟩⟩, ⟨.polynomial 2, [10, 55, 30, 58, 42], ⟨346, true, (201011/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (201011/1000000)⟩, ⟨28, true, (121811/1000000)⟩, ⟨237, true, (168099/500000)⟩, ⟨235, true, (514127/1000000)⟩, ⟨18, true, (100731/200000)⟩, ⟨568, false, (419263/1000000)⟩, ⟨58, true, (377647/500000)⟩, ⟨67, false, (55589/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 3, [10, 56, 31, 57, 43], ⟨356, true, (231081/1000000)⟩⟩, ⟨.polynomial 48, [58, 55, 31, 57, 16], ⟨138, true, (11759/62500)⟩⟩, ⟨.polynomial 69, [10, 14, 69, 34, 23], ⟨457, true, (23427/250000)⟩⟩, ⟨.polynomial 49, [16, 57, 68, 2, 8], ⟨36, true, (132051/1000000)⟩⟩, ⟨.polynomial 57, [17, 33, 69, 54, 9], ⟨16, true, (237513/1000000)⟩⟩, ⟨.polynomial 58, [14, 66, 72, 7, 25], ⟨27, true, (19659/125000)⟩⟩, ⟨.polynomial 7, [75, 58, 12, 64, 47], ⟨358, true, (106663/1000000)⟩⟩, ⟨.polynomial 62, [66, 20, 63, 15, 7, 30, 51], ⟨146, true, (5637/15625)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (5637/15625)⟩, ⟨358, true, (106663/1000000)⟩, ⟨27, true, (19659/125000)⟩, ⟨16, true, (237513/1000000)⟩, ⟨36, true, (132051/1000000)⟩, ⟨457, true, (23427/250000)⟩, ⟨138, true, (11759/62500)⟩, ⟨356, true, (231081/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [64, 14, 62, 31, 6, 21, 52], ⟨168, true, (185213/1000000)⟩⟩, ⟨.polynomial 63, [72, 74, 1, 10, 71, 13, 50], ⟨126, true, (201713/1000000)⟩⟩, ⟨.polynomial 16, [18, 35, 62, 80, 16, 72, 51], ⟨256, true, (74667/500000)⟩⟩, ⟨.polynomial 18, [37, 9, 76, 70, 33, 67, 54], ⟨468, true, (218201/1000000)⟩⟩, ⟨.polynomial 19, [25, 10, 77, 69, 18, 68, 55], ⟨568, true, (304171/1000000)⟩⟩, ⟨.polynomial 19, [26, 11, 78, 70, 19, 69, 18], ⟨13, true, (95763/200000)⟩⟩, ⟨.polynomial 64, [38, 2, 20, 76, 15, 46, 48], ⟨46, true, (199273/1000000)⟩⟩, ⟨.polynomial 23, [87, 2, 18, 80, 39, 69, 59], ⟨268, true, (122603/1000000)⟩⟩]
def state28 : List Endpoint := [⟨268, true, (122603/1000000)⟩, ⟨46, true, (199273/1000000)⟩, ⟨13, true, (95763/200000)⟩, ⟨568, true, (304171/1000000)⟩, ⟨468, true, (218201/1000000)⟩, ⟨256, true, (74667/500000)⟩, ⟨126, true, (201713/1000000)⟩, ⟨168, true, (185213/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [10, 83, 77], ⟨25, true, (42909/125000)⟩⟩, ⟨.polynomial 65, [13, 2, 17], ⟨34, true, (106467/200000)⟩⟩, ⟨.polynomial 59, [62, 4, 75], ⟨15, true, (53753/200000)⟩⟩, ⟨.polynomial 66, [15, 32, 18], ⟨35, true, (181841/250000)⟩⟩, ⟨.polynomial 66, [64, 16, 33], ⟨356, false, (95053/250000)⟩⟩, ⟨.polynomial 25, [17, 35, 76], ⟨37, true, (187081/500000)⟩⟩, ⟨.polynomial 70, [90, 89, 19], ⟨45, true, (69927/250000)⟩⟩, ⟨.polynomial 26, [8, 88, 11], ⟨48, true, (255237/500000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (255237/500000)⟩, ⟨45, true, (69927/250000)⟩, ⟨37, true, (187081/500000)⟩, ⟨356, false, (95053/250000)⟩, ⟨35, true, (181841/250000)⟩, ⟨15, true, (53753/200000)⟩, ⟨34, true, (106467/200000)⟩, ⟨25, true, (42909/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨48, true, (255237/500000)⟩, ⟨45, true, (69927/250000)⟩, ⟨37, true, (187081/500000)⟩, ⟨356, false, (95053/250000)⟩, ⟨35, true, (181841/250000)⟩, ⟨15, true, (53753/200000)⟩, ⟨34, true, (106467/200000)⟩, ⟨25, true, (42909/125000)⟩, ⟨268, true, (122603/1000000)⟩, ⟨46, true, (199273/1000000)⟩, ⟨13, true, (95763/200000)⟩, ⟨568, true, (304171/1000000)⟩, ⟨468, true, (218201/1000000)⟩, ⟨256, true, (74667/500000)⟩, ⟨126, true, (201713/1000000)⟩, ⟨168, true, (185213/1000000)⟩, ⟨358, true, (106663/1000000)⟩, ⟨27, true, (19659/125000)⟩, ⟨16, true, (237513/1000000)⟩, ⟨36, true, (132051/1000000)⟩, ⟨356, true, (231081/1000000)⟩, ⟨67, false, (55589/200000)⟩, ⟨567, true, (14311/125000)⟩, ⟨56, true, (45529/125000)⟩, ⟨67, true, (149111/1000000)⟩, ⟨236, true, (137349/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 31, 36, 37, 38, 40, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [33, 57, 11], ⟨56, false, (119831/250000)⟩⟩, ⟨.polynomial 51, [24, 58, 12], ⟨58, true, (761403/1000000)⟩⟩, ⟨.polynomial 28, [20, 59, 17], ⟨18, true, (257863/500000)⟩⟩, ⟨.polynomial 52, [28, 16, 23], ⟨235, true, (129441/250000)⟩⟩, ⟨.polynomial 30, [17, 12, 15], ⟨258, true, (144027/250000)⟩⟩, ⟨.polynomial 71, [54, 8, 53], ⟨156, true, (11851/31250)⟩⟩, ⟨.polynomial 55, [24, 27], ⟨17, true, (172981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 60, 66, 24, 11, 3], ⟨357, true, (14511/62500)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (14511/62500)⟩, ⟨17, true, (172981/1000000)⟩, ⟨156, true, (11851/31250)⟩, ⟨258, true, (144027/250000)⟩, ⟨235, true, (129441/250000)⟩, ⟨18, true, (257863/500000)⟩, ⟨58, true, (761403/1000000)⟩, ⟨56, false, (119831/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [48, 61, 67, 25, 6, 3], ⟨578, true, (124701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [46, 29, 32, 28, 19, 14], ⟨16, true, (47893/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [47, 2, 69, 12, 47], ⟨357, false, (409333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [47, 59, 1, 30, 17, 62], ⟨346, true, (206467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [48, 60, 2, 31, 16, 61], ⟨356, true, (58959/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [49, 61, 3, 32, 14, 65, 58], ⟨456, true, (36379/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 57, 7, 74, 76, 68, 28], ⟨267, true, (53213/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [14, 37, 39, 74, 16, 1], ⟨457, true, (47521/500000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (47521/500000)⟩, ⟨267, true, (53213/500000)⟩, ⟨456, true, (36379/250000)⟩, ⟨356, true, (58959/250000)⟩, ⟨346, true, (206467/1000000)⟩, ⟨357, false, (409333/1000000)⟩, ⟨16, true, (47893/200000)⟩, ⟨578, true, (124701/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [49, 27, 73, 39, 21, 13], ⟨16, true, (24283/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 28, 74, 40, 81, 13, 73], ⟨236, true, (138069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [51, 29, 75, 41, 55, 34], ⟨356, false, (187469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 7, 73, 1, 36, 21, 79], ⟨67, true, (6109/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [49, 32, 28, 74, 27, 21, 18], ⟨56, true, (368599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 33, 29, 75, 74, 5, 12], ⟨567, true, (57709/500000)⟩⟩, ⟨.polynomial 67, [41, 31, 10], ⟨34, true, (537791/1000000)⟩⟩, ⟨.polynomial 35, [42, 2, 10], ⟨35, true, (368243/500000)⟩⟩]
def state32 : List Endpoint := [⟨35, true, (368243/500000)⟩, ⟨34, true, (537791/1000000)⟩, ⟨567, true, (57709/500000)⟩, ⟨56, true, (368599/1000000)⟩, ⟨67, true, (6109/40000)⟩, ⟨356, false, (187469/500000)⟩, ⟨236, true, (138069/1000000)⟩, ⟨16, true, (24283/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [43, 4, 71], ⟨37, true, (23611/62500)⟩⟩, ⟨.polynomial 68, [85, 84, 9], ⟨45, true, (140521/500000)⟩⟩, ⟨.polynomial 39, [25, 85, 4], ⟨67, false, (135453/500000)⟩⟩, ⟨.polynomial 40, [6, 84, 38], ⟨58, true, (76577/100000)⟩⟩, ⟨.polynomial 40, [61, 7, 85], ⟨568, false, (25931/62500)⟩⟩, ⟨.polynomial 60, [12, 86, 44], ⟨18, true, (521043/1000000)⟩⟩, ⟨.polynomial 42, [12, 43, 17], ⟨235, true, (523239/1000000)⟩⟩, ⟨.polynomial 56, [13, 16, 78], ⟨237, true, (67499/200000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (67499/200000)⟩, ⟨235, true, (523239/1000000)⟩, ⟨18, true, (521043/1000000)⟩, ⟨568, false, (25931/62500)⟩, ⟨58, true, (76577/100000)⟩, ⟨67, false, (135453/500000)⟩, ⟨45, true, (140521/500000)⟩, ⟨37, true, (23611/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 61, [96, 4, 39, 93, 69], ⟨28, true, (61837/500000)⟩⟩, ⟨.polynomial 2, [10, 81, 52, 84, 69], ⟨346, true, (51809/250000)⟩⟩, ⟨.polynomial 3, [10, 82, 53, 83, 70], ⟨356, true, (237121/1000000)⟩⟩, ⟨.polynomial 48, [84, 81, 51, 83, 16], ⟨138, true, (95881/500000)⟩⟩, ⟨.polynomial 69, [10, 14, 95, 22, 35], ⟨457, true, (47953/500000)⟩⟩, ⟨.polynomial 49, [16, 83, 94, 2, 8], ⟨36, true, (135773/1000000)⟩⟩, ⟨.polynomial 57, [17, 53, 95, 32, 9], ⟨16, true, (249551/1000000)⟩⟩, ⟨.polynomial 58, [14, 92, 98, 7, 28], ⟨27, true, (40627/250000)⟩⟩]
def state34 : List Endpoint := [⟨27, true, (40627/250000)⟩, ⟨16, true, (249551/1000000)⟩, ⟨36, true, (135773/1000000)⟩, ⟨457, true, (47953/500000)⟩, ⟨138, true, (95881/500000)⟩, ⟨356, true, (237121/1000000)⟩, ⟨346, true, (51809/250000)⟩, ⟨28, true, (61837/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨27, true, (40627/250000)⟩, ⟨16, true, (249551/1000000)⟩, ⟨36, true, (135773/1000000)⟩, ⟨457, true, (47953/500000)⟩, ⟨138, true, (95881/500000)⟩, ⟨356, true, (237121/1000000)⟩, ⟨346, true, (51809/250000)⟩, ⟨28, true, (61837/500000)⟩, ⟨235, true, (523239/1000000)⟩, ⟨18, true, (521043/1000000)⟩, ⟨568, false, (25931/62500)⟩, ⟨58, true, (76577/100000)⟩, ⟨67, false, (135453/500000)⟩, ⟨45, true, (140521/500000)⟩, ⟨567, true, (57709/500000)⟩, ⟨56, true, (368599/1000000)⟩, ⟨67, true, (6109/40000)⟩, ⟨236, true, (138069/1000000)⟩, ⟨456, true, (36379/250000)⟩, ⟨48, true, (255237/500000)⟩, ⟨15, true, (53753/200000)⟩, ⟨25, true, (42909/125000)⟩, ⟨268, true, (122603/1000000)⟩, ⟨46, true, (199273/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (25534387033/31500500000)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 26, 40, 45, 47, 48, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [59, 42, 11, 48, 32], ⟨358, true, (107957/1000000)⟩⟩, ⟨.polynomial 62, [50, 16, 47, 14, 7, 21, 36], ⟨146, true, (73933/200000)⟩⟩, ⟨.polynomial 9, [48, 13, 46, 22, 6, 17, 37], ⟨168, true, (47603/250000)⟩⟩, ⟨.polynomial 63, [56, 58, 1, 10, 55, 12, 35], ⟨126, true, (103107/500000)⟩⟩, ⟨.polynomial 16, [17, 26, 46, 64, 15, 56, 36], ⟨256, true, (9489/62500)⟩⟩, ⟨.polynomial 18, [28, 9, 60, 54, 24, 51, 39], ⟨468, true, (222411/1000000)⟩⟩, ⟨.polynomial 19, [21, 10, 61, 53, 17, 52, 40], ⟨568, true, (19307/62500)⟩⟩, ⟨.polynomial 19, [22, 11, 62, 54, 18, 53, 17], ⟨13, true, (245699/500000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (245699/500000)⟩, ⟨568, true, (19307/62500)⟩, ⟨468, true, (222411/1000000)⟩, ⟨256, true, (9489/62500)⟩, ⟨126, true, (103107/500000)⟩, ⟨168, true, (47603/250000)⟩, ⟨146, true, (73933/200000)⟩, ⟨358, true, (107957/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 64, [29, 2, 19, 60, 15, 26, 33], ⟨46, true, (204243/1000000)⟩⟩, ⟨.polynomial 23, [71, 2, 17, 64, 30, 53, 44], ⟨268, true, (124717/1000000)⟩⟩, ⟨.polynomial 24, [10, 67, 61], ⟨25, true, (87127/250000)⟩⟩, ⟨.polynomial 65, [13, 2, 17], ⟨34, true, (136813/250000)⟩⟩, ⟨.polynomial 59, [47, 4, 59], ⟨15, true, (70337/250000)⟩⟩, ⟨.polynomial 66, [15, 28, 18], ⟨35, true, (741493/1000000)⟩⟩, ⟨.polynomial 66, [49, 16, 29], ⟨356, false, (372123/1000000)⟩⟩, ⟨.polynomial 25, [17, 31, 60], ⟨37, true, (190749/500000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (190749/500000)⟩, ⟨356, false, (372123/1000000)⟩, ⟨35, true, (741493/1000000)⟩, ⟨15, true, (70337/250000)⟩, ⟨34, true, (136813/250000)⟩, ⟨25, true, (87127/250000)⟩, ⟨268, true, (124717/1000000)⟩, ⟨46, true, (204243/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [74, 73, 19], ⟨45, true, (140953/500000)⟩⟩, ⟨.polynomial 26, [8, 72, 11], ⟨48, true, (259827/500000)⟩⟩, ⟨.polynomial 51, [49, 73, 11], ⟨56, false, (474583/1000000)⟩⟩, ⟨.polynomial 51, [34, 74, 12], ⟨58, true, (770511/1000000)⟩⟩, ⟨.polynomial 52, [37, 15, 25], ⟨235, true, (263507/500000)⟩⟩, ⟨.polynomial 30, [16, 11, 14], ⟨258, true, (585453/1000000)⟩⟩, ⟨.polynomial 71, [69, 7, 68], ⟨156, true, (387321/1000000)⟩⟩, ⟨.polynomial 55, [24, 35], ⟨17, true, (91733/500000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (91733/500000)⟩, ⟨156, true, (387321/1000000)⟩, ⟨258, true, (585453/1000000)⟩, ⟨235, true, (263507/500000)⟩, ⟨58, true, (770511/1000000)⟩, ⟨56, false, (474583/1000000)⟩, ⟨48, true, (259827/500000)⟩, ⟨45, true, (140953/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 75, 81, 24, 10, 3], ⟨357, true, (47307/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 76, 82, 25, 5, 3], ⟨578, true, (252843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [61, 31, 41, 28, 88, 15], ⟨26, true, (18619/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [62, 32, 42, 29, 19, 14], ⟨16, true, (250233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [63, 3, 85, 12, 63], ⟨357, false, (401997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 75, 1, 31, 17, 78], ⟨346, true, (106137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [64, 76, 2, 32, 16, 77], ⟨356, true, (48317/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 77, 3, 33, 14, 81, 74], ⟨456, true, (72913/500000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (72913/500000)⟩, ⟨356, true, (48317/200000)⟩, ⟨346, true, (106137/500000)⟩, ⟨357, false, (401997/1000000)⟩, ⟨16, true, (250233/1000000)⟩, ⟨26, true, (18619/200000)⟩, ⟨578, true, (252843/1000000)⟩, ⟨357, true, (47307/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 73, 8, 90, 5, 84, 28], ⟨267, true, (53497/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [14, 47, 49, 90, 16, 1], ⟨457, true, (19427/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 27, 89, 49, 96, 13, 88], ⟨236, true, (2781/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 5, 87, 0, 35, 19, 93], ⟨67, true, (19501/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [63, 30, 26, 88, 25, 19, 16], ⟨56, true, (933/2500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 31, 27, 89, 88, 3, 11], ⟨567, true, (23261/200000)⟩⟩, ⟨.polynomial 67, [40, 29, 8], ⟨34, true, (55229/100000)⟩⟩, ⟨.polynomial 35, [41, 2, 8], ⟨35, true, (375279/500000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (375279/500000)⟩, ⟨34, true, (55229/100000)⟩, ⟨567, true, (23261/200000)⟩, ⟨56, true, (933/2500)⟩, ⟨67, true, (19501/125000)⟩, ⟨236, true, (2781/20000)⟩, ⟨457, true, (19427/200000)⟩, ⟨267, true, (53497/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨35, true, (375279/500000)⟩, ⟨34, true, (55229/100000)⟩, ⟨567, true, (23261/200000)⟩, ⟨56, true, (933/2500)⟩, ⟨67, true, (19501/125000)⟩, ⟨236, true, (2781/20000)⟩, ⟨457, true, (19427/200000)⟩, ⟨267, true, (53497/500000)⟩, ⟨456, true, (72913/500000)⟩, ⟨356, true, (48317/200000)⟩, ⟨357, false, (401997/1000000)⟩, ⟨156, true, (387321/1000000)⟩, ⟨56, false, (474583/1000000)⟩, ⟨48, true, (259827/500000)⟩, ⟨15, true, (70337/250000)⟩, ⟨25, true, (87127/250000)⟩, ⟨268, true, (124717/1000000)⟩, ⟨46, true, (204243/1000000)⟩, ⟨13, true, (245699/500000)⟩, ⟨568, true, (19307/62500)⟩, ⟨256, true, (9489/62500)⟩, ⟨168, true, (47603/250000)⟩, ⟨146, true, (73933/200000)⟩, ⟨358, true, (107957/1000000)⟩, ⟨36, true, (135773/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17, 21, 22, 27, 29, 30, 31, 32, 33, 35, 37, 38, 39, 42, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [35, 24, 3], ⟨356, false, (183761/500000)⟩⟩, ⟨.polynomial 37, [25, 5, 46], ⟨37, true, (384781/1000000)⟩⟩, ⟨.polynomial 68, [60, 59, 8], ⟨45, true, (56627/200000)⟩⟩, ⟨.polynomial 39, [15, 60, 5], ⟨67, false, (132639/500000)⟩⟩, ⟨.polynomial 40, [7, 59, 23], ⟨58, true, (96889/125000)⟩⟩, ⟨.polynomial 40, [36, 8, 60], ⟨568, false, (82059/200000)⟩⟩, ⟨.polynomial 42, [11, 26, 15], ⟨235, true, (532459/1000000)⟩⟩, ⟨.polynomial 56, [12, 14, 52], ⟨237, true, (84761/250000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (84761/250000)⟩, ⟨235, true, (532459/1000000)⟩, ⟨568, false, (82059/200000)⟩, ⟨58, true, (96889/125000)⟩, ⟨67, false, (132639/500000)⟩, ⟨45, true, (56627/200000)⟩, ⟨37, true, (384781/1000000)⟩, ⟨356, false, (183761/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [69, 11, 23, 32, 43], ⟨26, true, (93583/1000000)⟩⟩, ⟨.polynomial 2, [10, 55, 33, 58, 43], ⟨346, true, (26623/125000)⟩⟩, ⟨.polynomial 3, [10, 56, 34, 57, 44], ⟨356, true, (242863/1000000)⟩⟩, ⟨.polynomial 48, [58, 55, 34, 57, 10], ⟨138, true, (195959/1000000)⟩⟩, ⟨.polynomial 69, [9, 14, 69, 20, 24], ⟨457, true, (97963/1000000)⟩⟩, ⟨.polynomial 49, [16, 57, 68, 2, 7], ⟨36, true, (3491/25000)⟩⟩, ⟨.polynomial 57, [17, 35, 69, 25, 8], ⟨16, true, (260989/1000000)⟩⟩, ⟨.polynomial 58, [13, 66, 72, 7, 25], ⟨27, true, (167453/1000000)⟩⟩]
def state41 : List Endpoint := [⟨27, true, (167453/1000000)⟩, ⟨16, true, (260989/1000000)⟩, ⟨36, true, (3491/25000)⟩, ⟨457, true, (97963/1000000)⟩, ⟨138, true, (195959/1000000)⟩, ⟨356, true, (242863/1000000)⟩, ⟨346, true, (26623/125000)⟩, ⟨26, true, (93583/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 7, [75, 58, 11, 64, 48], ⟨358, true, (10911/100000)⟩⟩, ⟨.polynomial 73, [70, 3, 39, 78, 69, 35, 53], ⟨126, true, (210763/1000000)⟩⟩, ⟨.polynomial 62, [67, 21, 64, 15, 8, 32, 53], ⟨146, true, (94539/250000)⟩⟩, ⟨.polynomial 9, [65, 14, 63, 33, 7, 22, 54], ⟨168, true, (48883/250000)⟩⟩, ⟨.polynomial 16, [17, 36, 62, 11, 15, 72, 52], ⟨256, true, (77093/500000)⟩⟩, ⟨.polynomial 18, [38, 9, 76, 70, 34, 67, 55], ⟨468, true, (14153/62500)⟩⟩, ⟨.polynomial 19, [25, 10, 77, 69, 17, 68, 56], ⟨568, true, (313939/1000000)⟩⟩, ⟨.polynomial 19, [26, 11, 78, 70, 18, 69, 17], ⟨13, true, (252497/500000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (252497/500000)⟩, ⟨568, true, (313939/1000000)⟩, ⟨468, true, (14153/62500)⟩, ⟨256, true, (77093/500000)⟩, ⟨168, true, (48883/250000)⟩, ⟨146, true, (94539/250000)⟩, ⟨126, true, (210763/1000000)⟩, ⟨358, true, (10911/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 21, [85, 32, 24, 76, 39, 14, 52], ⟨46, true, (104643/500000)⟩⟩, ⟨.polynomial 23, [86, 2, 18, 80, 40, 69, 60], ⟨268, true, (1981/15625)⟩⟩, ⟨.polynomial 24, [10, 83, 77], ⟨25, true, (353453/1000000)⟩⟩, ⟨.polynomial 65, [13, 2, 17], ⟨34, true, (56191/100000)⟩⟩, ⟨.polynomial 59, [63, 4, 75], ⟨15, true, (9217/31250)⟩⟩, ⟨.polynomial 66, [15, 32, 18], ⟨35, true, (755703/1000000)⟩⟩, ⟨.polynomial 66, [65, 16, 33], ⟨356, false, (72731/200000)⟩⟩, ⟨.polynomial 25, [17, 35, 76], ⟨37, true, (48581/125000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (48581/125000)⟩, ⟨356, false, (72731/200000)⟩, ⟨35, true, (755703/1000000)⟩, ⟨15, true, (9217/31250)⟩, ⟨34, true, (56191/100000)⟩, ⟨25, true, (353453/1000000)⟩, ⟨268, true, (1981/15625)⟩, ⟨46, true, (104643/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 70, [90, 89, 19], ⟨45, true, (283963/1000000)⟩⟩, ⟨.polynomial 26, [8, 88, 11], ⟨48, true, (264367/500000)⟩⟩, ⟨.polynomial 51, [65, 89, 11], ⟨56, false, (117389/250000)⟩⟩, ⟨.polynomial 51, [38, 90, 12], ⟨58, true, (780139/1000000)⟩⟩, ⟨.polynomial 28, [21, 91, 16], ⟨18, true, (549521/1000000)⟩⟩, ⟨.polynomial 52, [42, 16, 26], ⟨235, true, (536099/1000000)⟩⟩, ⟨.polynomial 30, [17, 12, 15], ⟨258, true, (594909/1000000)⟩⟩, ⟨.polynomial 71, [86, 8, 85], ⟨156, true, (395789/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (395789/1000000)⟩, ⟨258, true, (594909/1000000)⟩, ⟨235, true, (536099/1000000)⟩, ⟨18, true, (549521/1000000)⟩, ⟨58, true, (780139/1000000)⟩, ⟨56, false, (117389/250000)⟩, ⟨48, true, (264367/500000)⟩, ⟨45, true, (283963/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨156, true, (395789/1000000)⟩, ⟨258, true, (594909/1000000)⟩, ⟨235, true, (536099/1000000)⟩, ⟨18, true, (549521/1000000)⟩, ⟨58, true, (780139/1000000)⟩, ⟨56, false, (117389/250000)⟩, ⟨48, true, (264367/500000)⟩, ⟨45, true, (283963/1000000)⟩, ⟨37, true, (48581/125000)⟩, ⟨35, true, (755703/1000000)⟩, ⟨15, true, (9217/31250)⟩, ⟨34, true, (56191/100000)⟩, ⟨25, true, (353453/1000000)⟩, ⟨268, true, (1981/15625)⟩, ⟨46, true, (104643/500000)⟩, ⟨13, true, (252497/500000)⟩, ⟨568, true, (313939/1000000)⟩, ⟨468, true, (14153/62500)⟩, ⟨256, true, (77093/500000)⟩, ⟨168, true, (48883/250000)⟩, ⟨146, true, (94539/250000)⟩, ⟨126, true, (210763/1000000)⟩, ⟨358, true, (10911/100000)⟩, ⟨27, true, (167453/1000000)⟩, ⟨16, true, (260989/1000000)⟩, ⟨36, true, (3491/25000)⟩, ⟨356, true, (242863/1000000)⟩, ⟨67, false, (132639/500000)⟩, ⟨567, true, (23261/200000)⟩, ⟨56, true, (933/2500)⟩, ⟨67, true, (19501/125000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 36, 42, 43, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [24, 27], ⟨17, true, (19331/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [45, 58, 64, 24, 10, 3], ⟨357, true, (240879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [46, 59, 65, 25, 6, 3], ⟨578, true, (128201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [44, 29, 32, 28, 70, 15], ⟨26, true, (95909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [45, 30, 33, 29, 19, 14], ⟨16, true, (262009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [46, 3, 68, 13, 46], ⟨357, false, (394847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 58, 1, 31, 17, 61], ⟨346, true, (218189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [47, 59, 2, 32, 16, 60], ⟨356, true, (61873/250000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (61873/250000)⟩, ⟨346, true, (218189/1000000)⟩, ⟨357, false, (394847/1000000)⟩, ⟨16, true, (262009/1000000)⟩, ⟨26, true, (95909/1000000)⟩, ⟨578, true, (128201/500000)⟩, ⟨357, true, (240879/1000000)⟩, ⟨17, true, (19331/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 60, 3, 33, 15, 64, 57], ⟨456, true, (36529/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 56, 8, 73, 5, 67, 30], ⟨267, true, (107903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [15, 38, 40, 73, 17, 1], ⟨457, true, (49637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [48, 27, 72, 40, 21, 14], ⟨16, true, (265273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 28, 73, 41, 79, 14, 72], ⟨236, true, (70007/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 32, 74, 1, 20, 62, 61], ⟨456, true, (36589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 7, 72, 1, 37, 22, 78], ⟨67, true, (159273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [48, 32, 28, 73, 27, 22, 19], ⟨56, true, (188861/500000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (188861/500000)⟩, ⟨67, true, (159273/1000000)⟩, ⟨456, true, (36589/250000)⟩, ⟨236, true, (70007/500000)⟩, ⟨16, true, (265273/1000000)⟩, ⟨457, true, (49637/500000)⟩, ⟨267, true, (107903/1000000)⟩, ⟨456, true, (36529/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [49, 33, 29, 74, 73, 5, 13], ⟨567, true, (11723/100000)⟩⟩, ⟨.polynomial 67, [42, 31, 10], ⟨34, true, (113423/200000)⟩⟩, ⟨.polynomial 35, [43, 2, 10], ⟨35, true, (382427/500000)⟩⟩, ⟨.polynomial 35, [60, 44, 3], ⟨356, false, (359133/1000000)⟩⟩, ⟨.polynomial 37, [45, 5, 71], ⟨37, true, (391913/1000000)⟩⟩, ⟨.polynomial 68, [85, 84, 10], ⟨45, true, (142637/500000)⟩⟩, ⟨.polynomial 39, [27, 85, 5], ⟨67, false, (129663/500000)⟩⟩, ⟨.polynomial 40, [7, 84, 39], ⟨58, true, (784661/1000000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (784661/1000000)⟩, ⟨67, false, (129663/500000)⟩, ⟨45, true, (142637/500000)⟩, ⟨37, true, (391913/1000000)⟩, ⟨356, false, (359133/1000000)⟩, ⟨35, true, (382427/500000)⟩, ⟨34, true, (113423/200000)⟩, ⟨567, true, (11723/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [61, 8, 85], ⟨568, false, (405773/1000000)⟩⟩, ⟨.polynomial 42, [12, 43, 17], ⟨235, true, (135423/250000)⟩⟩, ⟨.polynomial 56, [13, 16, 77], ⟨237, true, (340917/1000000)⟩⟩, ⟨.polynomial 72, [94, 11, 39, 52, 68], ⟨26, true, (24097/250000)⟩⟩, ⟨.polynomial 2, [10, 80, 53, 83, 68], ⟨346, true, (218923/1000000)⟩⟩, ⟨.polynomial 3, [10, 81, 54, 82, 69], ⟨356, true, (124391/500000)⟩⟩, ⟨.polynomial 48, [83, 80, 52, 82, 10], ⟨138, true, (40167/200000)⟩⟩, ⟨.polynomial 69, [9, 14, 94, 17, 36], ⟨457, true, (100209/1000000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (100209/1000000)⟩, ⟨138, true, (40167/200000)⟩, ⟨356, true, (124391/500000)⟩, ⟨346, true, (218923/1000000)⟩, ⟨26, true, (24097/250000)⟩, ⟨237, true, (340917/1000000)⟩, ⟨235, true, (135423/250000)⟩, ⟨568, false, (405773/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨457, true, (100209/1000000)⟩, ⟨138, true, (40167/200000)⟩, ⟨356, true, (124391/500000)⟩, ⟨346, true, (218923/1000000)⟩, ⟨26, true, (24097/250000)⟩, ⟨237, true, (340917/1000000)⟩, ⟨235, true, (135423/250000)⟩, ⟨568, false, (405773/1000000)⟩, ⟨58, true, (784661/1000000)⟩, ⟨67, false, (129663/500000)⟩, ⟨45, true, (142637/500000)⟩, ⟨37, true, (391913/1000000)⟩, ⟨35, true, (382427/500000)⟩, ⟨567, true, (11723/100000)⟩, ⟨56, true, (188861/500000)⟩, ⟨67, true, (159273/1000000)⟩, ⟨456, true, (36589/250000)⟩, ⟨236, true, (70007/500000)⟩, ⟨357, false, (394847/1000000)⟩, ⟨156, true, (395789/1000000)⟩, ⟨48, true, (264367/500000)⟩, ⟨15, true, (9217/31250)⟩, ⟨25, true, (353453/1000000)⟩, ⟨268, true, (1981/15625)⟩, ⟨46, true, (104643/500000)⟩, ⟨13, true, (252497/500000)⟩, ⟨168, true, (48883/250000)⟩, ⟨146, true, (94539/250000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 26, 32, 38, 42, 44, 45, 46, 47, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [14, 47, 58, 2, 7], ⟨36, true, (143589/1000000)⟩⟩, ⟨.polynomial 57, [15, 27, 59, 20, 8], ⟨16, true, (136363/500000)⟩⟩, ⟨.polynomial 58, [13, 56, 62, 7, 20], ⟨27, true, (86303/500000)⟩⟩, ⟨.polynomial 7, [65, 48, 11, 54, 38], ⟨358, true, (11029/100000)⟩⟩, ⟨.polynomial 73, [60, 3, 31, 68, 59, 29, 43], ⟨126, true, (43293/200000)⟩⟩, ⟨.polynomial 62, [57, 19, 54, 15, 8, 26, 43], ⟨146, true, (15483/40000)⟩⟩, ⟨.polynomial 9, [55, 14, 53, 27, 7, 20, 44], ⟨168, true, (2011/10000)⟩⟩, ⟨.polynomial 16, [17, 30, 52, 11, 15, 62, 42], ⟨256, true, (156849/1000000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (156849/1000000)⟩, ⟨168, true, (2011/10000)⟩, ⟨146, true, (15483/40000)⟩, ⟨126, true, (43293/200000)⟩, ⟨358, true, (11029/100000)⟩, ⟨27, true, (86303/500000)⟩, ⟨16, true, (136363/500000)⟩, ⟨36, true, (143589/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [32, 9, 66, 60, 28, 57, 45], ⟨468, true, (230771/1000000)⟩⟩, ⟨.polynomial 19, [23, 10, 67, 59, 17, 58, 46], ⟨568, true, (159709/500000)⟩⟩, ⟨.polynomial 19, [24, 11, 68, 60, 18, 59, 17], ⟨13, true, (519533/1000000)⟩⟩, ⟨.polynomial 21, [75, 27, 23, 66, 33, 14, 42], ⟨46, true, (26913/125000)⟩⟩, ⟨.polynomial 23, [76, 2, 18, 70, 34, 59, 50], ⟨268, true, (12887/100000)⟩⟩, ⟨.polynomial 24, [10, 73, 67], ⟨25, true, (179303/500000)⟩⟩, ⟨.polynomial 65, [13, 2, 17], ⟨34, true, (72227/125000)⟩⟩, ⟨.polynomial 59, [53, 4, 65], ⟨15, true, (309483/1000000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (309483/1000000)⟩, ⟨34, true, (72227/125000)⟩, ⟨25, true, (179303/500000)⟩, ⟨268, true, (12887/100000)⟩, ⟨46, true, (26913/125000)⟩, ⟨13, true, (519533/1000000)⟩, ⟨568, true, (159709/500000)⟩, ⟨468, true, (230771/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [15, 30, 18], ⟨35, true, (770093/1000000)⟩⟩, ⟨.polynomial 66, [55, 16, 31], ⟨356, false, (22199/62500)⟩⟩, ⟨.polynomial 25, [17, 33, 66], ⟨37, true, (197931/500000)⟩⟩, ⟨.polynomial 70, [80, 79, 19], ⟨45, true, (286209/1000000)⟩⟩, ⟨.polynomial 26, [8, 78, 11], ⟨48, true, (21563/40000)⟩⟩, ⟨.polynomial 51, [55, 79, 11], ⟨56, false, (464077/1000000)⟩⟩, ⟨.polynomial 51, [36, 80, 12], ⟨58, true, (39507/50000)⟩⟩, ⟨.polynomial 28, [21, 81, 16], ⟨18, true, (283413/500000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (283413/500000)⟩, ⟨58, true, (39507/50000)⟩, ⟨56, false, (464077/1000000)⟩, ⟨48, true, (21563/40000)⟩, ⟨45, true, (286209/1000000)⟩, ⟨37, true, (197931/500000)⟩, ⟨356, false, (22199/62500)⟩, ⟨35, true, (770093/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 52, [41, 16, 26], ⟨235, true, (109129/200000)⟩⟩, ⟨.polynomial 71, [75, 7, 74], ⟨156, true, (20213/50000)⟩⟩, ⟨.polynomial 55, [24, 35], ⟨17, true, (203591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 81, 87, 24, 10, 2], ⟨357, true, (122671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [66, 30, 42, 27, 92, 14], ⟨26, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 31, 43, 28, 18, 13], ⟨16, true, (274591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [68, 2, 90, 11, 68], ⟨357, false, (387633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 80, 1, 30, 16, 83], ⟨346, true, (112181/500000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (112181/500000)⟩, ⟨357, false, (387633/1000000)⟩, ⟨16, true, (274591/1000000)⟩, ⟨26, true, (3953/40000)⟩, ⟨357, true, (122671/500000)⟩, ⟨17, true, (203591/1000000)⟩, ⟨156, true, (20213/50000)⟩, ⟨235, true, (109129/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [69, 81, 2, 31, 15, 82], ⟨356, true, (63377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 82, 3, 32, 13, 86, 79], ⟨456, true, (2288/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 78, 7, 95, 5, 89, 29], ⟨267, true, (13621/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [13, 48, 50, 95, 15, 1], ⟨457, true, (101643/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [14, 49, 51, 96, 13, 26], ⟨578, true, (263607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [71, 27, 95, 51, 21, 13], ⟨16, true, (277109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 28, 96, 52, 102, 13, 95], ⟨236, true, (141027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [72, 32, 97, 1, 19, 85, 84], ⟨456, true, (148367/1000000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (148367/1000000)⟩, ⟨236, true, (141027/1000000)⟩, ⟨16, true, (277109/1000000)⟩, ⟨578, true, (263607/1000000)⟩, ⟨457, true, (101643/1000000)⟩, ⟨267, true, (13621/125000)⟩, ⟨456, true, (2288/15625)⟩, ⟨356, true, (63377/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨456, true, (148367/1000000)⟩, ⟨236, true, (141027/1000000)⟩, ⟨578, true, (263607/1000000)⟩, ⟨457, true, (101643/1000000)⟩, ⟨267, true, (13621/125000)⟩, ⟨356, true, (63377/250000)⟩, ⟨346, true, (112181/500000)⟩, ⟨357, false, (387633/1000000)⟩, ⟨156, true, (20213/50000)⟩, ⟨58, true, (39507/50000)⟩, ⟨56, false, (464077/1000000)⟩, ⟨48, true, (21563/40000)⟩, ⟨45, true, (286209/1000000)⟩, ⟨37, true, (197931/500000)⟩, ⟨15, true, (309483/1000000)⟩, ⟨25, true, (179303/500000)⟩, ⟨268, true, (12887/100000)⟩, ⟨46, true, (26913/125000)⟩, ⟨13, true, (519533/1000000)⟩, ⟨568, true, (159709/500000)⟩, ⟨468, true, (230771/1000000)⟩, ⟨256, true, (156849/1000000)⟩, ⟨168, true, (2011/10000)⟩, ⟨146, true, (15483/40000)⟩, ⟨358, true, (11029/100000)⟩, ⟨27, true, (86303/500000)⟩, ⟨36, true, (143589/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 7, 8, 9, 14, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 6, 53, 1, 25, 13, 59], ⟨67, true, (81369/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [30, 21, 17, 54, 16, 13, 10], ⟨56, true, (95633/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [31, 22, 18, 55, 54, 5, 4], ⟨567, true, (14841/125000)⟩⟩, ⟨.polynomial 67, [29, 20, 9], ⟨34, true, (116651/200000)⟩⟩, ⟨.polynomial 35, [30, 2, 9], ⟨35, true, (779629/1000000)⟩⟩, ⟨.polynomial 35, [42, 31, 3], ⟨356, false, (175187/500000)⟩⟩, ⟨.polynomial 37, [32, 5, 53], ⟨37, true, (399327/1000000)⟩⟩, ⟨.polynomial 68, [66, 65, 10], ⟨45, true, (287643/1000000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (287643/1000000)⟩, ⟨37, true, (399327/1000000)⟩, ⟨356, false, (175187/500000)⟩, ⟨35, true, (779629/1000000)⟩, ⟨34, true, (116651/200000)⟩, ⟨567, true, (14841/125000)⟩, ⟨56, true, (95633/250000)⟩, ⟨67, true, (81369/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 39, [18, 66, 5], ⟨67, false, (252349/1000000)⟩⟩, ⟨.polynomial 40, [7, 65, 28], ⟨58, true, (15899/20000)⟩⟩, ⟨.polynomial 40, [43, 8, 66], ⟨568, false, (400963/1000000)⟩⟩, ⟨.polynomial 42, [12, 32, 16], ⟨235, true, (68923/125000)⟩⟩, ⟨.polynomial 56, [13, 16, 59], ⟨237, true, (68599/200000)⟩⟩, ⟨.polynomial 72, [74, 11, 28, 39, 50], ⟨26, true, (19867/200000)⟩⟩, ⟨.polynomial 74, [75, 38, 9, 69, 44], ⟨38, true, (13739/125000)⟩⟩, ⟨.polynomial 2, [11, 63, 41, 66, 51], ⟨346, true, (28141/125000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (28141/125000)⟩, ⟨38, true, (13739/125000)⟩, ⟨26, true, (19867/200000)⟩, ⟨237, true, (68599/200000)⟩, ⟨235, true, (68923/125000)⟩, ⟨568, false, (400963/1000000)⟩, ⟨58, true, (15899/20000)⟩, ⟨67, false, (252349/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 3, [11, 64, 42, 65, 52], ⟨356, true, (254851/1000000)⟩⟩, ⟨.polynomial 48, [66, 63, 41, 65, 11], ⟨138, true, (206169/1000000)⟩⟩, ⟨.polynomial 75, [13, 15, 76, 1, 28], ⟨357, true, (250529/1000000)⟩⟩, ⟨.polynomial 69, [11, 16, 77, 19, 29], ⟨457, true, (51661/500000)⟩⟩, ⟨.polynomial 49, [18, 66, 76, 3, 9], ⟨36, true, (29567/200000)⟩⟩, ⟨.polynomial 57, [19, 43, 77, 29, 10], ⟨16, true, (14281/50000)⟩⟩, ⟨.polynomial 58, [15, 74, 80, 9, 29], ⟨27, true, (11131/62500)⟩⟩, ⟨.polynomial 7, [8, 67, 13, 73, 57], ⟨358, true, (111757/1000000)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (111757/1000000)⟩, ⟨27, true, (11131/62500)⟩, ⟨16, true, (14281/50000)⟩, ⟨36, true, (29567/200000)⟩, ⟨457, true, (51661/500000)⟩, ⟨357, true, (250529/1000000)⟩, ⟨138, true, (206169/1000000)⟩, ⟨356, true, (254851/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 73, [78, 3, 47, 85, 77, 42, 62], ⟨126, true, (222563/1000000)⟩⟩, ⟨.polynomial 9, [73, 15, 71, 39, 7, 23, 62], ⟨168, true, (51791/250000)⟩⟩, ⟨.polynomial 16, [18, 42, 70, 12, 16, 79, 60], ⟨256, true, (159679/1000000)⟩⟩, ⟨.polynomial 18, [44, 9, 83, 78, 38, 75, 63], ⟨468, true, (235799/1000000)⟩⟩, ⟨.polynomial 19, [26, 10, 84, 77, 18, 76, 64], ⟨568, true, (325423/1000000)⟩⟩, ⟨.polynomial 19, [27, 11, 85, 78, 19, 77, 18], ⟨13, true, (10713/20000)⟩⟩, ⟨.polynomial 21, [91, 30, 25, 83, 45, 14, 60], ⟨46, true, (22183/100000)⟩⟩, ⟨.polynomial 23, [92, 2, 19, 87, 46, 77, 68], ⟨268, true, (65541/500000)⟩⟩]
def state57 : List Endpoint := [⟨268, true, (65541/500000)⟩, ⟨46, true, (22183/100000)⟩, ⟨13, true, (10713/20000)⟩, ⟨568, true, (325423/1000000)⟩, ⟨468, true, (235799/1000000)⟩, ⟨256, true, (159679/1000000)⟩, ⟨168, true, (51791/250000)⟩, ⟨126, true, (222563/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨268, true, (65541/500000)⟩, ⟨46, true, (22183/100000)⟩, ⟨13, true, (10713/20000)⟩, ⟨568, true, (325423/1000000)⟩, ⟨468, true, (235799/1000000)⟩, ⟨256, true, (159679/1000000)⟩, ⟨168, true, (51791/250000)⟩, ⟨126, true, (222563/1000000)⟩, ⟨358, true, (111757/1000000)⟩, ⟨27, true, (11131/62500)⟩, ⟨16, true, (14281/50000)⟩, ⟨36, true, (29567/200000)⟩, ⟨457, true, (51661/500000)⟩, ⟨357, true, (250529/1000000)⟩, ⟨356, true, (254851/1000000)⟩, ⟨346, true, (28141/125000)⟩, ⟨67, false, (252349/1000000)⟩, ⟨567, true, (14841/125000)⟩, ⟨56, true, (95633/250000)⟩, ⟨67, true, (81369/500000)⟩, ⟨456, true, (148367/1000000)⟩, ⟨236, true, (141027/1000000)⟩, ⟨25, true, (179303/500000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (50474640249/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (50392881/251000000)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 23, 29, 30, 31, 32, 33, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 76, [22, 34, 24], ⟨15, false, (128667/200000)⟩⟩, ⟨.polynomial 24, [10, 53, 48], ⟨25, true, (5689/15625)⟩⟩, ⟨.polynomial 65, [13, 3, 17], ⟨34, true, (594793/1000000)⟩⟩, ⟨.polynomial 59, [36, 5, 47], ⟨15, true, (407/1250)⟩⟩, ⟨.polynomial 66, [15, 22, 18], ⟨35, true, (392609/500000)⟩⟩, ⟨.polynomial 66, [38, 16, 23], ⟨356, false, (21633/62500)⟩⟩, ⟨.polynomial 25, [17, 25, 48], ⟨37, true, (403573/1000000)⟩⟩, ⟨.polynomial 70, [60, 59, 19], ⟨45, true, (144661/500000)⟩⟩]
def state58 : List Endpoint := [⟨45, true, (144661/500000)⟩, ⟨37, true, (403573/1000000)⟩, ⟨356, false, (21633/62500)⟩, ⟨35, true, (392609/500000)⟩, ⟨15, true, (407/1250)⟩, ⟨34, true, (594793/1000000)⟩, ⟨25, true, (5689/15625)⟩, ⟨15, false, (128667/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 26, [9, 58, 12], ⟨48, true, (550629/1000000)⟩⟩, ⟨.polynomial 51, [38, 59, 12], ⟨56, false, (57259/125000)⟩⟩, ⟨.polynomial 51, [28, 60, 13], ⟨58, true, (160191/200000)⟩⟩, ⟨.polynomial 28, [21, 61, 17], ⟨18, true, (73223/125000)⟩⟩, ⟨.polynomial 52, [33, 17, 26], ⟨235, true, (555557/1000000)⟩⟩, ⟨.polynomial 71, [57, 7, 56], ⟨156, true, (103329/250000)⟩⟩, ⟨.polynomial 55, [24, 30], ⟨17, true, (53791/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [48, 29, 33, 26, 70, 13], ⟨26, true, (101999/1000000)⟩⟩]
def state59 : List Endpoint := [⟨26, true, (101999/1000000)⟩, ⟨17, true, (53791/250000)⟩, ⟨156, true, (103329/250000)⟩, ⟨235, true, (555557/1000000)⟩, ⟨18, true, (73223/125000)⟩, ⟨58, true, (160191/200000)⟩, ⟨56, false, (57259/125000)⟩, ⟨48, true, (550629/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [49, 30, 34, 27, 18, 12], ⟨16, true, (288693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [50, 30, 69, 10, 50], ⟨357, false, (189961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 61, 1, 29, 15, 64], ⟨346, true, (230981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [51, 62, 2, 30, 14, 63], ⟨356, true, (259927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [51, 58, 5, 73, 4, 68, 27], ⟨267, true, (110113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [11, 38, 40, 73, 13, 41], ⟨457, true, (105111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 39, 41, 74, 11, 25], ⟨578, true, (273669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [52, 26, 73, 41, 19, 11], ⟨16, true, (290203/1000000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (290203/1000000)⟩, ⟨578, true, (273669/1000000)⟩, ⟨457, true, (105111/1000000)⟩, ⟨267, true, (110113/1000000)⟩, ⟨356, true, (259927/1000000)⟩, ⟨346, true, (230981/1000000)⟩, ⟨357, false, (189961/500000)⟩, ⟨16, true, (288693/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 27, 74, 42, 79, 11, 73], ⟨236, true, (142079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [53, 31, 75, 1, 17, 65, 64], ⟨456, true, (7539/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 7, 74, 1, 35, 19, 79], ⟨67, true, (10409/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [52, 31, 27, 75, 25, 19, 16], ⟨56, true, (388131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [53, 32, 28, 76, 75, 6, 5], ⟨567, true, (120863/1000000)⟩⟩, ⟨.polynomial 67, [40, 30, 10], ⟨34, true, (300323/500000)⟩⟩, ⟨.polynomial 35, [41, 2, 10], ⟨35, true, (795893/1000000)⟩⟩, ⟨.polynomial 35, [64, 42, 3], ⟨356, false, (340529/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, false, (340529/1000000)⟩, ⟨35, true, (795893/1000000)⟩, ⟨34, true, (300323/500000)⟩, ⟨567, true, (120863/1000000)⟩, ⟨56, true, (388131/1000000)⟩, ⟨67, true, (10409/62500)⟩, ⟨456, true, (7539/50000)⟩, ⟨236, true, (142079/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨356, false, (340529/1000000)⟩, ⟨35, true, (795893/1000000)⟩, ⟨34, true, (300323/500000)⟩, ⟨567, true, (120863/1000000)⟩, ⟨56, true, (388131/1000000)⟩, ⟨67, true, (10409/62500)⟩, ⟨456, true, (7539/50000)⟩, ⟨236, true, (142079/1000000)⟩, ⟨457, true, (105111/1000000)⟩, ⟨267, true, (110113/1000000)⟩, ⟨356, true, (259927/1000000)⟩, ⟨357, false, (189961/500000)⟩, ⟨156, true, (103329/250000)⟩, ⟨56, false, (57259/125000)⟩, ⟨48, true, (550629/1000000)⟩, ⟨25, true, (5689/15625)⟩, ⟨15, false, (128667/200000)⟩, ⟨268, true, (65541/500000)⟩, ⟨46, true, (22183/100000)⟩, ⟨13, true, (10713/20000)⟩, ⟨568, true, (325423/1000000)⟩, ⟨256, true, (159679/1000000)⟩, ⟨168, true, (51791/250000)⟩, ⟨358, true, (111757/1000000)⟩, ⟨36, true, (29567/200000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 18, 22, 23, 30, 31, 32, 33, 34, 35, 37, 38, 40, 43, 55, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 37, [24, 5, 40], ⟨37, true, (407379/1000000)⟩⟩, ⟨.polynomial 68, [52, 51, 9], ⟨45, true, (291111/1000000)⟩⟩, ⟨.polynomial 39, [15, 52, 5], ⟨67, false, (244209/1000000)⟩⟩, ⟨.polynomial 40, [7, 51, 23], ⟨58, true, (403277/500000)⟩⟩, ⟨.polynomial 40, [34, 8, 52], ⟨568, false, (98841/250000)⟩⟩, ⟨.polynomial 42, [12, 26, 15], ⟨235, true, (112337/200000)⟩⟩, ⟨.polynomial 56, [13, 15, 46], ⟨237, true, (43149/125000)⟩⟩, ⟨.polynomial 72, [60, 11, 22, 31, 40], ⟨26, true, (102593/1000000)⟩⟩]
def state62 : List Endpoint := [⟨26, true, (102593/1000000)⟩, ⟨237, true, (43149/125000)⟩, ⟨235, true, (112337/200000)⟩, ⟨568, false, (98841/250000)⟩, ⟨58, true, (403277/500000)⟩, ⟨67, false, (244209/1000000)⟩, ⟨45, true, (291111/1000000)⟩, ⟨37, true, (407379/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 74, [61, 31, 9, 55, 35], ⟨38, true, (112101/1000000)⟩⟩, ⟨.polynomial 2, [11, 50, 33, 53, 41], ⟨346, true, (115903/500000)⟩⟩, ⟨.polynomial 3, [11, 51, 34, 52, 42], ⟨356, true, (261431/1000000)⟩⟩, ⟨.polynomial 48, [53, 50, 34, 52, 11], ⟨138, true, (21253/100000)⟩⟩, ⟨.polynomial 75, [13, 15, 62, 1, 25], ⟨357, true, (131537/500000)⟩⟩, ⟨.polynomial 69, [11, 16, 63, 19, 26], ⟨457, true, (53711/500000)⟩⟩, ⟨.polynomial 77, [33, 50, 63, 56, 30], ⟨139, true, (173773/1000000)⟩⟩, ⟨.polynomial 78, [59, 51, 0, 53, 40], ⟨149, true, (47099/500000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (47099/500000)⟩, ⟨139, true, (173773/1000000)⟩, ⟨457, true, (53711/500000)⟩, ⟨357, true, (131537/500000)⟩, ⟨138, true, (21253/100000)⟩, ⟨356, true, (261431/1000000)⟩, ⟨346, true, (115903/500000)⟩, ⟨38, true, (112101/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [20, 55, 64, 5, 11], ⟨36, true, (76397/500000)⟩⟩, ⟨.polynomial 57, [21, 39, 65, 29, 12], ⟨16, true, (75149/250000)⟩⟩, ⟨.polynomial 58, [17, 63, 68, 11, 29], ⟨27, true, (184219/1000000)⟩⟩, ⟨.polynomial 7, [10, 56, 15, 62, 50], ⟨358, true, (113461/1000000)⟩⟩, ⟨.polynomial 11, [20, 49, 62, 68, 61, 16, 32], ⟨38, false, (57789/200000)⟩⟩, ⟨.polynomial 16, [19, 38, 58, 13, 17, 67, 52], ⟨256, true, (40741/250000)⟩⟩, ⟨.polynomial 18, [40, 10, 70, 66, 36, 63, 54], ⟨468, true, (60401/250000)⟩⟩, ⟨.polynomial 19, [27, 11, 71, 65, 19, 64, 55], ⟨568, true, (83137/250000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (83137/250000)⟩, ⟨468, true, (60401/250000)⟩, ⟨256, true, (40741/250000)⟩, ⟨38, false, (57789/200000)⟩, ⟨358, true, (113461/1000000)⟩, ⟨27, true, (184219/1000000)⟩, ⟨16, true, (75149/250000)⟩, ⟨36, true, (76397/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 19, [28, 12, 72, 66, 20, 65, 19], ⟨13, true, (555129/1000000)⟩⟩, ⟨.polynomial 19, [20, 57, 29, 13, 21, 66, 67], ⟨68, false, (19401/125000)⟩⟩, ⟨.polynomial 21, [79, 32, 27, 72, 41, 16, 53], ⟨46, true, (229007/1000000)⟩⟩, ⟨.polynomial 22, [7, 32, 23, 67, 18, 30, 60], ⟨678, true, (24519/200000)⟩⟩, ⟨.polynomial 23, [81, 4, 22, 76, 43, 67, 61], ⟨268, true, (66757/500000)⟩⟩, ⟨.polynomial 24, [10, 79, 74], ⟨25, true, (370219/1000000)⟩⟩, ⟨.polynomial 65, [13, 3, 20], ⟨34, true, (613607/1000000)⟩⟩, ⟨.polynomial 59, [64, 6, 73], ⟨15, true, (345079/1000000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (345079/1000000)⟩, ⟨34, true, (613607/1000000)⟩, ⟨25, true, (370219/1000000)⟩, ⟨268, true, (66757/500000)⟩, ⟨678, true, (24519/200000)⟩, ⟨46, true, (229007/1000000)⟩, ⟨68, false, (19401/125000)⟩, ⟨13, true, (555129/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨15, true, (345079/1000000)⟩, ⟨34, true, (613607/1000000)⟩, ⟨25, true, (370219/1000000)⟩, ⟨268, true, (66757/500000)⟩, ⟨678, true, (24519/200000)⟩, ⟨46, true, (229007/1000000)⟩, ⟨68, false, (19401/125000)⟩, ⟨13, true, (555129/1000000)⟩, ⟨568, true, (83137/250000)⟩, ⟨468, true, (60401/250000)⟩, ⟨256, true, (40741/250000)⟩, ⟨38, false, (57789/200000)⟩, ⟨27, true, (184219/1000000)⟩, ⟨16, true, (75149/250000)⟩, ⟨36, true, (76397/500000)⟩, ⟨149, true, (47099/500000)⟩, ⟨457, true, (53711/500000)⟩, ⟨357, true, (131537/500000)⟩, ⟨356, true, (261431/1000000)⟩, ⟨237, true, (43149/125000)⟩, ⟨568, false, (98841/250000)⟩, ⟨67, false, (244209/1000000)⟩, ⟨567, true, (120863/1000000)⟩, ⟨56, true, (388131/1000000)⟩, ⟨67, true, (10409/62500)⟩, ⟨456, true, (7539/50000)⟩, ⟨236, true, (142079/1000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (125185109880963/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 25, 27, 29, 35, 36, 37, 38, 39, 58, 60, 62, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 66, [14, 23, 18], ⟨35, true, (200589/250000)⟩⟩, ⟨.polynomial 66, [32, 15, 24], ⟨356, false, (33557/100000)⟩⟩, ⟨.polynomial 25, [16, 26, 38], ⟨37, true, (206169/500000)⟩⟩, ⟨.polynomial 70, [50, 49, 19], ⟨45, true, (146711/500000)⟩⟩, ⟨.polynomial 26, [9, 48, 13], ⟨48, true, (563611/1000000)⟩⟩, ⟨.polynomial 51, [34, 49, 13], ⟨56, false, (450947/1000000)⟩⟩, ⟨.polynomial 51, [29, 50, 14], ⟨58, true, (813679/1000000)⟩⟩, ⟨.polynomial 79, [31, 51, 11], ⟨78, true, (382139/1000000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (382139/1000000)⟩, ⟨58, true, (813679/1000000)⟩, ⟨56, false, (450947/1000000)⟩, ⟨48, true, (563611/1000000)⟩, ⟨45, true, (146711/500000)⟩, ⟨37, true, (206169/500000)⟩, ⟨356, false, (33557/100000)⟩, ⟨35, true, (200589/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 52, [34, 18, 26], ⟨235, true, (283237/500000)⟩⟩, ⟨.polynomial 54, [51, 12, 18], ⟨248, true, (234059/500000)⟩⟩, ⟨.polynomial 71, [48, 8, 47], ⟨156, true, (211937/500000)⟩⟩, ⟨.polynomial 55, [24, 32], ⟨17, true, (114419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [44, 53, 58, 24, 7, 2, 47], ⟨478, true, (250701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [44, 31, 36, 27, 20, 13], ⟨16, true, (305979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [45, 31, 60, 11, 45], ⟨357, false, (371157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [45, 52, 1, 29, 16, 55], ⟨346, true, (238569/1000000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (238569/1000000)⟩, ⟨357, false, (371157/1000000)⟩, ⟨16, true, (305979/1000000)⟩, ⟨478, true, (250701/1000000)⟩, ⟨17, true, (114419/500000)⟩, ⟨156, true, (211937/500000)⟩, ⟨248, true, (234059/500000)⟩, ⟨235, true, (283237/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [46, 53, 2, 30, 15, 54], ⟨356, true, (267349/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [11, 39, 41, 63, 46, 23], ⟨78, false, (492823/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [12, 40, 42, 64, 17, 1], ⟨357, true, (270183/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [13, 41, 43, 65, 15, 44], ⟨457, true, (54869/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [14, 42, 44, 66, 20, 9], ⟨157, true, (2811/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [15, 43, 45, 67, 14, 29], ⟨578, true, (35833/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [16, 44, 46, 68, 66, 42], ⟨678, false, (22867/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 31, 67, 46, 72, 14, 66], ⟨236, true, (143237/1000000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (143237/1000000)⟩, ⟨678, false, (22867/125000)⟩, ⟨578, true, (35833/125000)⟩, ⟨157, true, (2811/15625)⟩, ⟨457, true, (54869/500000)⟩, ⟨357, true, (270183/1000000)⟩, ⟨78, false, (492823/1000000)⟩, ⟨356, true, (267349/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (143237/1000000)⟩, ⟨678, false, (22867/125000)⟩, ⟨578, true, (35833/125000)⟩, ⟨157, true, (2811/15625)⟩, ⟨457, true, (54869/500000)⟩, ⟨357, true, (270183/1000000)⟩, ⟨78, false, (492823/1000000)⟩, ⟨346, true, (238569/1000000)⟩, ⟨357, false, (371157/1000000)⟩, ⟨478, true, (250701/1000000)⟩, ⟨17, true, (114419/500000)⟩, ⟨248, true, (234059/500000)⟩, ⟨78, true, (382139/1000000)⟩, ⟨58, true, (813679/1000000)⟩, ⟨48, true, (563611/1000000)⟩, ⟨45, true, (146711/500000)⟩, ⟨37, true, (206169/500000)⟩, ⟨35, true, (200589/250000)⟩, ⟨25, true, (370219/1000000)⟩, ⟨268, true, (66757/500000)⟩, ⟨13, true, (555129/1000000)⟩, ⟨468, true, (60401/250000)⟩, ⟨38, false, (57789/200000)⟩, ⟨27, true, (184219/1000000)⟩, ⟨36, true, (76397/500000)⟩, ⟨149, true, (47099/500000)⟩, ⟨237, true, (43149/125000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 17, 19, 20, 21, 23, 26, 27, 31, 33, 35, 36, 38, 39, 43, 51, 52, 57, 58, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 7, 34, 0, 23, 16, 39], ⟨67, true, (170971/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [28, 22, 20, 35, 19, 16, 14], ⟨56, true, (78969/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [29, 23, 21, 36, 35, 6, 4], ⟨567, true, (4947/40000)⟩⟩]
def state69 : List Endpoint := [⟨567, true, (4947/40000)⟩, ⟨56, true, (78969/200000)⟩, ⟨67, true, (170971/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-370219/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((57789/200000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-200589/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-555129/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-563611/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-813679/1000000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-47099/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-43149/125000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-250701/1000000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-114419/500000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-2811/15625),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-270183/1000000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-170971/1000000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-78969/200000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-76397/500000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-206169/500000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-382139/1000000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((492823/1000000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
def factor38 : Polynomial := [((353289/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor39 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-234059/500000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((371157/1000000),[])]
def factor41 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((22867/125000),[])]
def factor42 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-4947/40000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨25, true, (370219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((370219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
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
  · have he := hb (⟨38, false, (57789/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((57789/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (200589/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((200589/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (555129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((555129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (563611/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((563611/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (813679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((813679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (47099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((47099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (43149/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((43149/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (250701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((250701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (114419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((114419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (2811/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((2811/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (270183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((270183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (170971/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((170971/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (78969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((78969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (76397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((76397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (206169/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((206169/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (382139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((382139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, false, (492823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,7,8)) ≤ (((492823/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨45, true, (146711/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((146711/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (234059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((234059/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (371157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((371157/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, false, (22867/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (6,7,8)) ≤ (((22867/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (4947/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((4947/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((13201/62500),(241397/1000000)), ((5193/25000),(6027/25000)), ((826461/1000000),(108761/125000)), ((730003/1000000),(42751/50000)), ((772203/1000000),(219011/250000)), ((837057/1000000),(436957/500000)), ((258259/500000),(263377/500000)), ((118979/500000),(3868/15625)), ((441977/1000000),(588903/1000000)), ((138789/250000),(349747/500000)), ((963473/1000000),1), ((69577/500000),(45977/250000)), ((27691/200000),(305293/1000000)), ((121121/125000),1)]

def box0 : Box := [((169857/1000000),(243143/1000000)), ((131609/1000000),(266629/1000000)), ((98199/125000),(220/251)), ((171779/250000),(220/251)), ((328507/500000),(220/251)), ((100401/125000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((294981/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((31/251),(4509/12500)), ((31/251),(481459/1000000)), ((101431/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(169857/1000000)⟩, ⟨1,1,true,(131609/1000000)⟩, ⟨2,11,false,(4509/12500)⟩, ⟨3,2,true,(473/625)⟩, ⟨4,0,false,(243143/1000000)⟩, ⟨4,2,true,(98199/125000)⟩, ⟨4,5,true,(100401/125000)⟩, ⟨5,3,true,(171779/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((169857/1000000),(243143/1000000)), ((131609/1000000),(266629/1000000)), ((98199/125000),(54767/62500)), ((171779/250000),(220/251)), ((328507/500000),(220/251)), ((100401/125000),(875149/1000000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((294981/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((232807/250000),1), ((124851/1000000),(48729/250000)), ((131609/1000000),(481459/1000000)), ((105189/125000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(78221/250000)⟩, ⟨6,10,true,(232807/250000)⟩, ⟨6,11,false,(48729/250000)⟩, ⟨7,12,true,(131609/1000000)⟩, ⟨8,11,true,(124851/1000000)⟩, ⟨9,2,false,(54767/62500)⟩, ⟨10,13,true,(105189/125000)⟩, ⟨11,5,false,(875149/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((169857/1000000),(243143/1000000)), ((131609/1000000),(266629/1000000)), ((98199/125000),(54767/62500)), ((171779/250000),(220/251)), ((328507/500000),(220/251)), ((100401/125000),(875149/1000000)), ((89223/200000),(276611/500000)), ((43301/200000),(12939/40000)), ((162229/500000),(666463/1000000)), ((231777/500000),(764829/1000000)), ((232807/250000),1), ((124851/1000000),(48729/250000)), ((131609/1000000),(201957/500000)), ((938861/1000000),1)]
def cutGroup2 : List Cut := [⟨11,12,false,(201957/500000)⟩, ⟨11,13,true,(938861/1000000)⟩, ⟨12,6,false,(276611/500000)⟩, ⟨12,7,false,(12939/40000)⟩, ⟨13,9,true,(231777/500000)⟩, ⟨14,8,false,(666463/1000000)⟩, ⟨15,8,true,(162229/500000)⟩, ⟨16,9,false,(764829/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((169857/1000000),(243143/1000000)), ((131609/1000000),(266629/1000000)), ((98199/125000),(54767/62500)), ((171779/250000),(220/251)), ((328507/500000),(220/251)), ((100401/125000),(875149/1000000)), ((490841/1000000),(276611/500000)), ((118979/500000),(279467/1000000)), ((87821/250000),(606259/1000000)), ((506261/1000000),(764829/1000000)), ((232807/250000),1), ((124851/1000000),(48729/250000)), ((131609/1000000),(201957/500000)), ((938861/1000000),1)]
def cutGroup3 : List Cut := [⟨17,8,false,(606259/1000000)⟩, ⟨18,9,true,(506261/1000000)⟩, ⟨19,8,true,(168063/500000)⟩, ⟨20,6,true,(490841/1000000)⟩, ⟨20,7,false,(279467/1000000)⟩, ⟨21,8,true,(87821/250000)⟩, ⟨22,7,true,(59247/250000)⟩, ⟨23,7,true,(118979/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((169857/1000000),(243143/1000000)), ((131609/1000000),(6027/25000)), ((98199/125000),(54767/62500)), ((7107/10000),(875149/1000000)), ((328507/500000),(54767/62500)), ((100401/125000),(875149/1000000)), ((490841/1000000),(276611/500000)), ((118979/500000),(279467/1000000)), ((87821/250000),(606259/1000000)), ((52471/100000),(754169/1000000)), ((232807/250000),1), ((15611/125000),(48729/250000)), ((131609/1000000),(201957/500000)), ((938861/1000000),1)]
def cutGroup4 : List Cut := [⟨24,1,false,(6027/25000)⟩, ⟨24,3,true,(7107/10000)⟩, ⟨25,9,true,(261449/500000)⟩, ⟨26,9,true,(52471/100000)⟩, ⟨27,9,false,(754169/1000000)⟩, ⟨28,3,false,(875149/1000000)⟩, ⟨29,4,false,(54767/62500)⟩, ⟨30,11,true,(15611/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((169857/1000000),(243143/1000000)), ((65937/500000),(6027/25000)), ((98199/125000),(219011/250000)), ((7107/10000),(437537/500000)), ((7107/10000),(219011/250000)), ((100401/125000),(437537/500000)), ((490841/1000000),(276611/500000)), ((118979/500000),(279467/1000000)), ((87821/250000),(606259/1000000)), ((52471/100000),(754169/1000000)), ((232807/250000),1), ((15611/125000),(48729/250000)), ((65937/500000),(50433/125000)), ((938861/1000000),1)]
def cutGroup5 : List Cut := [⟨31,2,false,(219011/250000)⟩, ⟨32,4,false,(219011/250000)⟩, ⟨33,3,false,(437537/500000)⟩, ⟨34,5,false,(437537/500000)⟩, ⟨34,12,false,(50433/125000)⟩, ⟨35,12,true,(65937/500000)⟩, ⟨36,1,true,(65937/500000)⟩, ⟨37,4,true,(7107/10000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((10169/50000),(241397/1000000)), ((5193/25000),(6027/25000)), ((826461/1000000),(219011/250000)), ((7107/10000),(437537/500000)), ((772203/1000000),(219011/250000)), ((837057/1000000),(437537/500000)), ((490841/1000000),(276611/500000)), ((118979/500000),(279467/1000000)), ((87821/250000),(606259/1000000)), ((52471/100000),(754169/1000000)), ((116887/125000),1), ((15611/125000),(45977/250000)), ((65937/500000),(50433/125000)), ((938861/1000000),1)]
def cutGroup6 : List Cut := [⟨0,0,true,(10169/50000)⟩, ⟨0,1,true,(5193/25000)⟩, ⟨0,4,true,(772203/1000000)⟩, ⟨4,0,false,(241397/1000000)⟩, ⟨4,2,true,(826461/1000000)⟩, ⟨4,5,true,(837057/1000000)⟩, ⟨6,10,true,(116887/125000)⟩, ⟨6,11,false,(45977/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((10169/50000),(241397/1000000)), ((5193/25000),(6027/25000)), ((826461/1000000),(108761/125000)), ((730003/1000000),(42751/50000)), ((772203/1000000),(219011/250000)), ((837057/1000000),(436957/500000)), ((490841/1000000),(276611/500000)), ((118979/500000),(279467/1000000)), ((87821/250000),(606259/1000000)), ((52471/100000),(754169/1000000)), ((963473/1000000),1), ((69577/500000),(45977/250000)), ((27691/200000),(305293/1000000)), ((938861/1000000),1)]
def cutGroup7 : List Cut := [⟨38,3,false,(42751/50000)⟩, ⟨7,12,true,(27691/200000)⟩, ⟨8,11,true,(69577/500000)⟩, ⟨39,3,true,(730003/1000000)⟩, ⟨9,2,false,(108761/125000)⟩, ⟨9,10,true,(963473/1000000)⟩, ⟨11,5,false,(436957/500000)⟩, ⟨11,12,false,(305293/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((10169/50000),(241397/1000000)), ((5193/25000),(6027/25000)), ((826461/1000000),(108761/125000)), ((730003/1000000),(42751/50000)), ((772203/1000000),(219011/250000)), ((837057/1000000),(436957/500000)), ((490841/1000000),(263377/500000)), ((118979/500000),(274029/1000000)), ((25899/62500),(588903/1000000)), ((138789/250000),(727621/1000000)), ((963473/1000000),1), ((69577/500000),(45977/250000)), ((27691/200000),(305293/1000000)), ((121121/125000),1)]
def cutGroup8 : List Cut := [⟨11,13,true,(121121/125000)⟩, ⟨12,6,false,(263377/500000)⟩, ⟨12,7,false,(274029/1000000)⟩, ⟨17,8,false,(604397/1000000)⟩, ⟨40,8,true,(25899/62500)⟩, ⟨18,9,true,(138789/250000)⟩, ⟨41,9,false,(727621/1000000)⟩, ⟨42,8,false,(588903/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨20,0,true,(13201/62500)⟩, ⟨20,6,true,(258259/500000)⟩, ⟨20,7,false,(3868/15625)⟩, ⟨21,8,true,(441977/1000000)⟩, ⟨21,9,false,(349747/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor22.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor22 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  exact coordinate_false p hbox hs hstate69


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmmp
