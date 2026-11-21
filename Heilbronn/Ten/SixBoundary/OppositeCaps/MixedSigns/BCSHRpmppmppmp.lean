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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppmppm

/-! The scalar contradiction of the BC/SH route Rpmppmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmppmp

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27394395753/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-16036488121/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11791441279/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-47734547363/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((5369916611/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-32714039411/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5093532939/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-61385751283/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-45537/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-106855285961/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1007367761/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-145752637497/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-11823564113/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((20570587747/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3499081449/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨138, false, (620275561799/1000000000000)⟩, ⟨358, false, (369619182833/1000000000000)⟩, ⟨135, false, (214021/250000)⟩, ⟨246, false, (285211744549/1000000000000)⟩, ⟨239, false, (731367/1000000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨235, false, (731367/1000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨69, false, (527327492123/1000000000000)⟩, ⟨59, false, (159592324437/250000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨49, false, (410208856223/500000000000)⟩, ⟨14, false, (93211/125000)⟩, ⟨45, false, (160685090843/250000000000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨34, false, (199662176869/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (30590506001/100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1704129043/12500000000)⟩, ⟨389, true, (5491512091/50000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (142375113017/250000000000)⟩, ⟨349, true, (157798650693/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (13196925667/50000000000)⟩, ⟨134, true, (273759/500000)⟩, ⟨345, true, (35979/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (179201748291/500000000000)⟩, ⟨124, true, (273759/500000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (50337823131/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (128359409653/200000000000)⟩, ⟨34, true, (215170415707/500000000000)⟩, ⟨28, true, (15569877427/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44615729153/250000000000)⟩, ⟨24, true, (89791143777/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (620275561799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((620275561799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (369619182833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((369619182833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (214021/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((214021/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) false (285211744549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((285211744549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (731367/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((731367/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (382257007587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((382257007587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (731367/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((731367/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (156527896707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((156527896707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (527327492123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((527327492123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (159592324437/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((159592324437/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (19949111431/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((19949111431/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (410208856223/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((410208856223/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (93211/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((93211/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160685090843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160685090843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (64151326493/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((64151326493/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (19949111431/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((19949111431/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (214021/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((214021/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (199662176869/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((199662176869/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (30590506001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-30590506001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1704129043/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1704129043/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,8,9) true (5491512091/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 8 9 false
              [(-1,[10, 13]), (1,[2, 13]), (1,[11, 12]), (-1,[2, 11])] ((-5491512091/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (142375113017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-142375113017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (157798650693/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-157798650693/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (13196925667/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-13196925667/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (273759/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-273759/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (35979/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-35979/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (179201748291/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-179201748291/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (273759/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-273759/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (431534828271/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-431534828271/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (50337823131/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-50337823131/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (128359409653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-128359409653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (215170415707/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-215170415707/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (15569877427/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-15569877427/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44615729153/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44615729153/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (89791143777/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-89791143777/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(1,[35, 78]), (-1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,1,6,8⟩
def clause : Clause := [[(-1,[123, 268]), (-1,[236, 128]), (1,[238, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 7 8
def clause : Clause := [[(-1,[237, 58]), (-1,[378, 25]), (1,[278, 35]), (-1,[238, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(-1,[345, 268]), (-1,[458, 236]), (1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (1,[389, 246]), (-1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(-1,[26, 389]), (-1,[268, 39]), (1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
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
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (284089/250000)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(-1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 5 4 8 3 false (229/500) (38/125) (38/125) (284089/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (229/500) (210225297/1000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,5,4) false (210225297/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 5 4 true
              [(1,[3, 4]), (-1,[1, 3]), (-1,[]), (1,[1])] ((-210225297/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 51, 56, 52, 16], ⟨78, true, (170947/1000000)⟩⟩, ⟨.polynomial 1, [57, 51, 56, 52, 17], ⟨89, true, (220379/500000)⟩⟩, ⟨.polynomial 2, [49, 43, 48, 44, 7], ⟨126, true, (6203/40000)⟩⟩, ⟨.polynomial 3, [71, 32, 58, 47, 17], ⟨239, true, (198593/500000)⟩⟩, ⟨.polynomial 4, [64, 41, 60, 44, 21], ⟨358, true, (12501/100000)⟩⟩, ⟨.polynomial 5, [66, 39, 63, 44, 20], ⟨346, true, (142457/1000000)⟩⟩, ⟨.polynomial 6, [66, 40, 64, 41, 21], ⟨356, true, (35293/200000)⟩⟩, ⟨.polynomial 7, [65, 39, 62, 41, 22], ⟨369, true, (141749/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (141749/1000000)⟩, ⟨356, true, (35293/200000)⟩, ⟨346, true, (142457/1000000)⟩, ⟨358, true, (12501/100000)⟩, ⟨239, true, (198593/500000)⟩, ⟨126, true, (6203/40000)⟩, ⟨89, true, (220379/500000)⟩, ⟨78, true, (170947/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 45, 52, 47, 15], ⟨138, true, (285419/1000000)⟩⟩, ⟨.polynomial 9, [54, 46, 53, 47, 16], ⟨378, true, (79527/500000)⟩⟩, ⟨.polynomial 10, [54, 46, 6, 47, 17], ⟨389, true, (49907/250000)⟩⟩, ⟨.polynomial 11, [62, 37, 61, 38, 24], ⟨589, true, (102809/1000000)⟩⟩, ⟨.polynomial 12, [68, 39, 63, 49, 13], ⟨48, true, (178777/1000000)⟩⟩, ⟨.polynomial 13, [50, 35, 4, 40, 14], ⟨148, true, (148783/1000000)⟩⟩, ⟨.polynomial 14, [69, 40, 64, 50, 25], ⟨359, true, (37199/200000)⟩⟩, ⟨.polynomial 15, [70, 33, 63, 7, 23], ⟨379, true, (147393/1000000)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (147393/1000000)⟩, ⟨359, true, (37199/200000)⟩, ⟨148, true, (148783/1000000)⟩, ⟨48, true, (178777/1000000)⟩, ⟨589, true, (102809/1000000)⟩, ⟨389, true, (49907/250000)⟩, ⟨378, true, (79527/500000)⟩, ⟨138, true, (285419/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 67, 6, 82, 60, 68, 32], ⟨278, true, (25513/125000)⟩⟩, ⟨.polynomial 17, [57, 66, 45, 74, 56, 69, 19], ⟨47, true, (119543/1000000)⟩⟩, ⟨.polynomial 18, [78, 59, 13, 82, 69, 64, 32], ⟨256, true, (108577/500000)⟩⟩, ⟨.polynomial 19, [8, 83, 17, 65, 74, 60, 33], ⟨269, true, (120903/500000)⟩⟩, ⟨.polynomial 20, [60, 61, 47, 66, 57, 1, 23], ⟨358, true, (7403/50000)⟩⟩, ⟨.polynomial 21, [60, 62, 7, 67, 58, 18, 21], ⟨246, true, (127649/1000000)⟩⟩, ⟨.polynomial 22, [59, 2, 46, 68, 58, 63, 25], ⟨389, true, (212079/1000000)⟩⟩, ⟨.polynomial 23, [82, 64, 57, 85, 81, 65, 28], ⟨16, true, (185379/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (185379/1000000)⟩, ⟨389, true, (212079/1000000)⟩, ⟨246, true, (127649/1000000)⟩, ⟨358, true, (7403/50000)⟩, ⟨269, true, (120903/500000)⟩, ⟨256, true, (108577/500000)⟩, ⟨47, true, (119543/1000000)⟩, ⟨278, true, (25513/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 7, 55, 86, 81, 65, 29], ⟨67, true, (147839/1000000)⟩⟩, ⟨.polynomial 25, [92, 17, 3, 80, 89, 61, 29], ⟨46, true, (196063/1000000)⟩⟩, ⟨.polynomial 26, [90, 3, 67, 81, 88, 18, 30], ⟨68, true, (139357/1000000)⟩⟩, ⟨.polynomial 27, [93, 52, 79, 70, 90, 55, 39], ⟨257, true, (13443/125000)⟩⟩, ⟨.polynomial 28, [86, 2, 22], ⟨34, true, (2697/6250)⟩⟩, ⟨.polynomial 29, [87, 5, 63], ⟨13, true, (371379/1000000)⟩⟩, ⟨.polynomial 30, [88, 5, 61], ⟨37, true, (333839/1000000)⟩⟩, ⟨.polynomial 31, [89, 4, 61], ⟨38, true, (325357/1000000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (325357/1000000)⟩, ⟨37, true, (333839/1000000)⟩, ⟨13, true, (371379/1000000)⟩, ⟨34, true, (2697/6250)⟩, ⟨257, true, (13443/125000)⟩, ⟨68, true, (139357/1000000)⟩, ⟨46, true, (196063/1000000)⟩, ⟨67, true, (147839/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 16, 51], ⟨139, true, (333393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [48, 67, 9, 91, 4, 72], ⟨346, true, (142629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [49, 68, 10, 92, 89, 1], ⟨369, true, (149673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 69, 11, 93, 89, 75, 63], ⟨456, true, (29601/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [51, 70, 12, 94, 46, 38], ⟨156, false, (13993/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 71, 13, 95, 88, 16, 59], ⟨568, true, (3318/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 63, 87, 20, 88, 64, 59], ⟨579, true, (116197/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [49, 62, 88, 91, 7, 18, 30], ⟨378, true, (1939/10000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (1939/10000)⟩, ⟨579, true, (116197/1000000)⟩, ⟨568, true, (3318/15625)⟩, ⟨156, false, (13993/20000)⟩, ⟨456, true, (29601/200000)⟩, ⟨369, true, (149673/1000000)⟩, ⟨346, true, (142629/1000000)⟩, ⟨139, true, (333393/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨378, true, (1939/10000)⟩, ⟨579, true, (116197/1000000)⟩, ⟨568, true, (3318/15625)⟩, ⟨156, false, (13993/20000)⟩, ⟨456, true, (29601/200000)⟩, ⟨369, true, (149673/1000000)⟩, ⟨346, true, (142629/1000000)⟩, ⟨38, true, (325357/1000000)⟩, ⟨37, true, (333839/1000000)⟩, ⟨13, true, (371379/1000000)⟩, ⟨34, true, (2697/6250)⟩, ⟨257, true, (13443/125000)⟩, ⟨67, true, (147839/1000000)⟩, ⟨358, true, (7403/50000)⟩, ⟨269, true, (120903/500000)⟩, ⟨256, true, (108577/500000)⟩, ⟨359, true, (37199/200000)⟩, ⟨48, true, (178777/1000000)⟩, ⟨589, true, (102809/1000000)⟩, ⟨356, true, (35293/200000)⟩, ⟨78, true, (170947/1000000)⟩, ⟨358, false, (369619182833/1000000000000)⟩, ⟨135, false, (214021/250000)⟩, ⟨246, false, (285211744549/1000000000000)⟩, ⟨239, false, (731367/1000000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨235, false, (731367/1000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨69, false, (527327492123/1000000000000)⟩, ⟨59, false, (159592324437/250000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨14, false, (93211/125000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (157798650693/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨345, true, (35979/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (179201748291/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (50337823131/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (128359409653/200000000000)⟩, ⟨28, true, (15569877427/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44615729153/250000000000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 19, 20, 21, 25, 27, 28, 33, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 70, 71, 73, 74, 76, 77, 79, 80, 81, 82, 84, 86, 88, 89, 91, 92, 93, 94, 95, 98, 100, 102, 103, 104, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [29, 1, 56, 59, 67, 15, 14], ⟨267, true, (26553/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [29, 36, 57, 13, 65, 20, 17], ⟨357, true, (261203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [30, 37, 58, 14, 64, 7], ⟨379, true, (148791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [31, 38, 59, 15, 64, 7, 45], ⟨457, true, (121809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [32, 39, 60, 16, 62, 6, 22], ⟨578, true, (90051/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 24, 20, 60, 73, 14, 65], ⟨16, true, (99653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [31, 50, 58, 61, 76, 16, 23], ⟨46, true, (240463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [32, 51, 59, 62, 73, 15, 27], ⟨67, true, (85279/500000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (85279/500000)⟩, ⟨46, true, (240463/1000000)⟩, ⟨16, true, (99653/500000)⟩, ⟨578, true, (90051/500000)⟩, ⟨457, true, (121809/1000000)⟩, ⟨379, true, (148791/1000000)⟩, ⟨357, true, (261203/1000000)⟩, ⟨267, true, (26553/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [33, 52, 60, 63, 19, 6, 3], ⟨567, true, (8129/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [12, 46, 0, 48, 78, 77, 76], ⟨27, true, (2609/25000)⟩⟩, ⟨.polynomial 33, [73, 3, 16], ⟨34, true, (119023/250000)⟩⟩, ⟨.polynomial 34, [74, 5, 58], ⟨13, true, (192653/500000)⟩⟩, ⟨.polynomial 35, [75, 4, 57], ⟨37, true, (178279/500000)⟩⟩, ⟨.polynomial 36, [72, 69, 14], ⟨59, true, (302197/1000000)⟩⟩, ⟨.polynomial 37, [69, 13, 59], ⟨237, true, (63753/200000)⟩⟩, ⟨.polynomial 38, [70, 29, 20], ⟨239, true, (484479/1000000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (484479/1000000)⟩, ⟨237, true, (63753/200000)⟩, ⟨59, true, (302197/1000000)⟩, ⟨37, true, (178279/500000)⟩, ⟨13, true, (192653/500000)⟩, ⟨34, true, (119023/250000)⟩, ⟨27, true, (2609/25000)⟩, ⟨567, true, (8129/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [62, 13, 52], ⟨139, true, (334791/1000000)⟩⟩, ⟨.polynomial 40, [5, 75, 24, 77, 51], ⟨18, true, (300259/1000000)⟩⟩, ⟨.polynomial 0, [5, 76, 25, 77, 52], ⟨78, true, (107539/500000)⟩⟩, ⟨.polynomial 1, [26, 5, 81, 77, 53], ⟨89, true, (232341/500000)⟩⟩, ⟨.polynomial 5, [9, 67, 83, 70, 53], ⟨346, true, (74561/500000)⟩⟩, ⟨.polynomial 7, [84, 4, 83, 68, 54], ⟨369, true, (149877/1000000)⟩⟩, ⟨.polynomial 10, [76, 70, 6, 71, 49], ⟨389, true, (42519/200000)⟩⟩, ⟨.polynomial 12, [30, 66, 81, 72, 44], ⟨48, true, (190441/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (190441/1000000)⟩, ⟨389, true, (42519/200000)⟩, ⟨369, true, (149877/1000000)⟩, ⟨346, true, (74561/500000)⟩, ⟨89, true, (232341/500000)⟩, ⟨78, true, (107539/500000)⟩, ⟨18, true, (300259/1000000)⟩, ⟨139, true, (334791/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨48, true, (190441/1000000)⟩, ⟨389, true, (42519/200000)⟩, ⟨369, true, (149877/1000000)⟩, ⟨346, true, (74561/500000)⟩, ⟨89, true, (232341/500000)⟩, ⟨78, true, (107539/500000)⟩, ⟨18, true, (300259/1000000)⟩, ⟨237, true, (63753/200000)⟩, ⟨59, true, (302197/1000000)⟩, ⟨37, true, (178279/500000)⟩, ⟨13, true, (192653/500000)⟩, ⟨27, true, (2609/25000)⟩, ⟨46, true, (240463/1000000)⟩, ⟨457, true, (121809/1000000)⟩, ⟨378, true, (1939/10000)⟩, ⟨358, true, (7403/50000)⟩, ⟨356, true, (35293/200000)⟩, ⟨358, false, (369619182833/1000000000000)⟩, ⟨135, false, (214021/250000)⟩, ⟨246, false, (285211744549/1000000000000)⟩, ⟨239, false, (731367/1000000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨69, false, (527327492123/1000000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨14, false, (93211/125000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (157798650693/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨345, true, (35979/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (179201748291/500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (50337823131/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (128359409653/200000000000)⟩, ⟨28, true, (15569877427/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44615729153/250000000000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 17, 20, 24, 37, 43, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [55, 29, 49, 2, 23], ⟨379, true, (74413/500000)⟩⟩, ⟨.polynomial 16, [8, 52, 15, 62, 48, 53, 29], ⟨278, true, (231413/1000000)⟩⟩, ⟨.polynomial 18, [59, 47, 17, 61, 53, 50, 28], ⟨256, true, (221331/1000000)⟩⟩, ⟨.polynomial 19, [4, 62, 7, 51, 58, 48, 29], ⟨269, true, (62123/250000)⟩⟩, ⟨.polynomial 20, [48, 49, 40, 52, 46, 1, 23], ⟨358, true, (74711/500000)⟩⟩, ⟨.polynomial 22, [47, 1, 38, 53, 46, 50, 24], ⟨389, true, (214259/1000000)⟩⟩, ⟨.polynomial 23, [16, 51, 46, 64, 62, 52, 27], ⟨16, true, (105621/500000)⟩⟩, ⟨.polynomial 24, [63, 5, 45, 65, 16, 52, 28], ⟨67, true, (21669/125000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (21669/125000)⟩, ⟨16, true, (105621/500000)⟩, ⟨389, true, (214259/1000000)⟩, ⟨358, true, (74711/500000)⟩, ⟨269, true, (62123/250000)⟩, ⟨256, true, (221331/1000000)⟩, ⟨278, true, (231413/1000000)⟩, ⟨379, true, (74413/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [62, 47, 21, 18, 60, 51, 26], ⟨47, true, (8511/62500)⟩⟩, ⟨.polynomial 26, [68, 3, 54, 64, 67, 11, 29], ⟨68, true, (70509/500000)⟩⟩, ⟨.polynomial 28, [66, 22, 13], ⟨34, true, (96517/200000)⟩⟩, ⟨.polynomial 29, [67, 4, 51], ⟨13, true, (198621/500000)⟩⟩, ⟨.polynomial 30, [68, 4, 50], ⟨37, true, (44919/125000)⟩⟩, ⟨.polynomial 31, [69, 3, 50], ⟨38, true, (163509/500000)⟩⟩, ⟨.polynomial 32, [53, 13, 44], ⟨139, true, (167413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 55, 8, 71, 4, 58], ⟨346, true, (37517/250000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (37517/250000)⟩, ⟨139, true, (167413/500000)⟩, ⟨38, true, (163509/500000)⟩, ⟨37, true, (44919/125000)⟩, ⟨13, true, (198621/500000)⟩, ⟨34, true, (96517/200000)⟩, ⟨68, true, (70509/500000)⟩, ⟨47, true, (8511/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [43, 56, 9, 72, 71, 1], ⟨369, true, (74941/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [42, 51, 67, 8, 25, 52, 48], ⟨579, true, (11909/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [39, 55, 63, 66, 80, 7, 18], ⟨46, true, (127971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [40, 56, 64, 67, 79, 7, 25], ⟨16, true, (54361/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [41, 57, 65, 68, 31, 7, 25], ⟨67, true, (96667/500000)⟩⟩, ⟨.polynomial 33, [77, 2, 5], ⟨34, true, (49901/100000)⟩⟩, ⟨.polynomial 34, [78, 2, 62], ⟨13, true, (100861/250000)⟩⟩, ⟨.polynomial 35, [79, 2, 61], ⟨37, true, (189667/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (189667/500000)⟩, ⟨13, true, (100861/250000)⟩, ⟨34, true, (49901/100000)⟩, ⟨67, true, (96667/500000)⟩, ⟨16, true, (54361/250000)⟩, ⟨46, true, (127971/500000)⟩, ⟨579, true, (11909/100000)⟩, ⟨369, true, (74941/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨37, true, (189667/500000)⟩, ⟨13, true, (100861/250000)⟩, ⟨34, true, (49901/100000)⟩, ⟨16, true, (54361/250000)⟩, ⟨46, true, (127971/500000)⟩, ⟨579, true, (11909/100000)⟩, ⟨369, true, (74941/500000)⟩, ⟨38, true, (163509/500000)⟩, ⟨389, true, (214259/1000000)⟩, ⟨358, true, (74711/500000)⟩, ⟨27, true, (2609/25000)⟩, ⟨356, true, (35293/200000)⟩, ⟨358, false, (369619182833/1000000000000)⟩, ⟨246, false, (285211744549/1000000000000)⟩, ⟨239, false, (731367/1000000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨14, false, (93211/125000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (157798650693/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨345, true, (35979/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (50337823131/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (128359409653/200000000000)⟩, ⟨28, true, (15569877427/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 4, 5, 6, 7, 10, 18, 19, 35, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [42, 39, 5], ⟨59, true, (30509/100000)⟩⟩, ⟨.polynomial 42, [3, 43, 1, 45, 22], ⟨47, true, (143429/1000000)⟩⟩, ⟨.polynomial 40, [3, 43, 9, 45, 23], ⟨18, true, (38743/125000)⟩⟩, ⟨.polynomial 0, [3, 44, 10, 45, 24], ⟨78, true, (11337/50000)⟩⟩, ⟨.polynomial 1, [11, 3, 49, 45, 25], ⟨89, true, (466373/1000000)⟩⟩, ⟨.polynomial 5, [7, 36, 51, 39, 25], ⟨346, true, (152461/1000000)⟩⟩, ⟨.polynomial 12, [13, 34, 47, 39, 18], ⟨48, true, (190859/1000000)⟩⟩, ⟨.polynomial 18, [54, 43, 16, 56, 48, 45, 26], ⟨256, true, (221577/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (221577/1000000)⟩, ⟨48, true, (190859/1000000)⟩, ⟨346, true, (152461/1000000)⟩, ⟨89, true, (466373/1000000)⟩, ⟨78, true, (11337/50000)⟩, ⟨18, true, (38743/125000)⟩, ⟨47, true, (143429/1000000)⟩, ⟨59, true, (30509/100000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [16, 57, 3, 46, 53, 44, 27], ⟨269, true, (2491/10000)⟩⟩, ⟨.polynomial 20, [44, 45, 37, 47, 42, 1, 22], ⟨358, true, (74751/500000)⟩⟩, ⟨.polynomial 22, [43, 1, 35, 48, 42, 46, 23], ⟨389, true, (214457/1000000)⟩⟩, ⟨.polynomial 26, [60, 0, 47, 56, 59, 17, 25], ⟨68, true, (35261/250000)⟩⟩, ⟨.polynomial 28, [58, 16, 6], ⟨34, true, (501403/1000000)⟩⟩, ⟨.polynomial 31, [59, 1, 42], ⟨38, true, (81761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [34, 45, 17, 60, 1, 48], ⟨346, true, (15281/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [33, 41, 55, 13, 14, 42, 38], ⟨579, true, (119451/1000000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (119451/1000000)⟩, ⟨346, true, (15281/100000)⟩, ⟨38, true, (81761/250000)⟩, ⟨34, true, (501403/1000000)⟩, ⟨68, true, (35261/250000)⟩, ⟨389, true, (214457/1000000)⟩, ⟨358, true, (74751/500000)⟩, ⟨269, true, (2491/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [31, 45, 52, 54, 67, 3, 9], ⟨46, true, (130311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [32, 46, 53, 55, 67, 18, 14], ⟨16, true, (221309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [33, 47, 54, 56, 28, 18, 14], ⟨67, true, (25129/125000)⟩⟩, ⟨.polynomial 33, [65, 2, 4], ⟨34, true, (7913/15625)⟩⟩, ⟨.polynomial 34, [66, 2, 51], ⟨13, true, (407309/1000000)⟩⟩, ⟨.polynomial 35, [67, 2, 51], ⟨37, true, (48379/125000)⟩⟩, ⟨.polynomial 36, [64, 61, 6], ⟨59, true, (305451/1000000)⟩⟩, ⟨.polynomial 42, [3, 65, 1, 67, 44], ⟨47, true, (29209/200000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (29209/200000)⟩, ⟨59, true, (305451/1000000)⟩, ⟨37, true, (48379/125000)⟩, ⟨13, true, (407309/1000000)⟩, ⟨34, true, (7913/15625)⟩, ⟨67, true, (25129/125000)⟩, ⟨16, true, (221309/1000000)⟩, ⟨46, true, (130311/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [3, 65, 10, 67, 45], ⟨18, true, (3119/10000)⟩⟩, ⟨.polynomial 0, [3, 66, 11, 67, 46], ⟨78, true, (230623/1000000)⟩⟩, ⟨.polynomial 1, [12, 3, 71, 67, 47], ⟨89, true, (11663/25000)⟩⟩, ⟨.polynomial 5, [7, 58, 73, 61, 47], ⟨346, true, (76771/500000)⟩⟩, ⟨.polynomial 12, [14, 56, 69, 61, 40], ⟨48, true, (95433/500000)⟩⟩, ⟨.polynomial 18, [76, 65, 19, 78, 70, 67, 48], ⟨256, true, (27699/125000)⟩⟩, ⟨.polynomial 19, [19, 79, 3, 68, 75, 66, 49], ⟨269, true, (124581/500000)⟩⟩, ⟨.polynomial 20, [66, 67, 59, 69, 64, 1, 44], ⟨358, true, (149507/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (149507/1000000)⟩, ⟨269, true, (124581/500000)⟩, ⟨256, true, (27699/125000)⟩, ⟨48, true, (95433/500000)⟩, ⟨346, true, (76771/500000)⟩, ⟨89, true, (11663/25000)⟩, ⟨78, true, (230623/1000000)⟩, ⟨18, true, (3119/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [65, 1, 57, 70, 64, 68, 45], ⟨389, true, (214477/1000000)⟩⟩, ⟨.polynomial 26, [82, 0, 69, 78, 81, 39, 47], ⟨68, true, (141047/1000000)⟩⟩, ⟨.polynomial 28, [80, 17, 6], ⟨34, true, (126791/250000)⟩⟩, ⟨.polynomial 31, [81, 1, 64], ⟨38, true, (327047/1000000)⟩⟩, ⟨.polynomial 43, [74, 6, 47], ⟨235, true, (491057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 68, 19, 83, 2, 71], ⟨346, true, (153649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 64, 78, 14, 15, 65, 61], ⟨579, true, (14937/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [54, 68, 75, 77, 90, 4, 10], ⟨46, true, (10481/40000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (10481/40000)⟩, ⟨579, true, (14937/125000)⟩, ⟨346, true, (153649/1000000)⟩, ⟨235, true, (491057/1000000)⟩, ⟨38, true, (327047/1000000)⟩, ⟨34, true, (126791/250000)⟩, ⟨68, true, (141047/1000000)⟩, ⟨389, true, (214477/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨46, true, (10481/40000)⟩, ⟨579, true, (14937/125000)⟩, ⟨346, true, (153649/1000000)⟩, ⟨235, true, (491057/1000000)⟩, ⟨38, true, (327047/1000000)⟩, ⟨68, true, (141047/1000000)⟩, ⟨358, true, (149507/1000000)⟩, ⟨78, true, (230623/1000000)⟩, ⟨18, true, (3119/10000)⟩, ⟨37, true, (48379/125000)⟩, ⟨13, true, (407309/1000000)⟩, ⟨27, true, (2609/25000)⟩, ⟨358, false, (369619182833/1000000000000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨14, false, (93211/125000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (50337823131/250000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 8, 14, 15, 18, 19, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [13, 26, 31, 33, 43, 10, 8], ⟨16, true, (8909/40000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [14, 27, 32, 34, 12, 10, 8], ⟨67, true, (4077/20000)⟩⟩, ⟨.polynomial 44, [5, 15], ⟨258, true, (325871/1000000)⟩⟩, ⟨.polynomial 33, [44, 3, 5], ⟨34, true, (254337/500000)⟩⟩, ⟨.polynomial 34, [45, 3, 32], ⟨13, true, (16349/40000)⟩⟩, ⟨.polynomial 35, [46, 3, 32], ⟨37, true, (7797/20000)⟩⟩, ⟨.polynomial 36, [43, 40, 7], ⟨59, true, (38187/125000)⟩⟩, ⟨.polynomial 42, [3, 44, 1, 46, 26], ⟨47, true, (18369/125000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (18369/125000)⟩, ⟨59, true, (38187/125000)⟩, ⟨37, true, (7797/20000)⟩, ⟨13, true, (16349/40000)⟩, ⟨34, true, (254337/500000)⟩, ⟨258, true, (325871/1000000)⟩, ⟨67, true, (4077/20000)⟩, ⟨16, true, (8909/40000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [3, 44, 12, 46, 27], ⟨18, true, (62523/200000)⟩⟩, ⟨.polynomial 0, [3, 45, 13, 46, 28], ⟨78, true, (58011/250000)⟩⟩, ⟨.polynomial 5, [6, 38, 51, 40, 28], ⟨346, true, (153869/1000000)⟩⟩, ⟨.polynomial 12, [15, 36, 47, 40, 23], ⟨48, true, (190867/1000000)⟩⟩, ⟨.polynomial 45, [44, 37, 9, 41, 24], ⟨248, true, (152191/1000000)⟩⟩, ⟨.polynomial 28, [54, 13, 2], ⟨34, true, (254447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [32, 42, 13, 55, 0, 44], ⟨346, true, (153901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [31, 38, 50, 7, 8, 39, 36], ⟨579, true, (119501/1000000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (119501/1000000)⟩, ⟨346, true, (153901/1000000)⟩, ⟨34, true, (254447/500000)⟩, ⟨248, true, (152191/1000000)⟩, ⟨48, true, (190867/1000000)⟩, ⟨346, true, (153869/1000000)⟩, ⟨78, true, (58011/250000)⟩, ⟨18, true, (62523/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [29, 42, 47, 49, 60, 2, 4], ⟨46, true, (131223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [30, 43, 48, 50, 60, 12, 8], ⟨16, true, (223243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [31, 44, 49, 51, 29, 12, 8], ⟨67, true, (204881/1000000)⟩⟩, ⟨.polynomial 33, [60, 2, 4], ⟨34, true, (509347/1000000)⟩⟩, ⟨.polynomial 34, [61, 2, 48], ⟨13, true, (409243/1000000)⟩⟩, ⟨.polynomial 35, [62, 2, 48], ⟨37, true, (390881/1000000)⟩⟩, ⟨.polynomial 36, [59, 56, 6], ⟨59, true, (305501/1000000)⟩⟩, ⟨.polynomial 42, [3, 60, 1, 62, 42], ⟨47, true, (147267/1000000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (147267/1000000)⟩, ⟨59, true, (305501/1000000)⟩, ⟨37, true, (390881/1000000)⟩, ⟨13, true, (409243/1000000)⟩, ⟨34, true, (509347/1000000)⟩, ⟨67, true, (204881/1000000)⟩, ⟨16, true, (223243/1000000)⟩, ⟨46, true, (131223/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [3, 60, 28, 62, 43], ⟨18, true, (78219/250000)⟩⟩, ⟨.polynomial 0, [3, 61, 29, 62, 44], ⟨78, true, (232563/1000000)⟩⟩, ⟨.polynomial 5, [6, 54, 67, 56, 44], ⟨346, true, (153967/1000000)⟩⟩, ⟨.polynomial 28, [68, 10, 0], ⟨34, true, (509413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 56, 10, 69, 0, 58], ⟨346, true, (153977/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [45, 52, 64, 5, 6, 53, 50], ⟨579, true, (59751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [43, 56, 61, 63, 74, 2, 18], ⟨46, true, (65643/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [44, 57, 62, 64, 74, 10, 6], ⟨16, true, (223433/1000000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (223433/1000000)⟩, ⟨46, true, (65643/250000)⟩, ⟨579, true, (59751/500000)⟩, ⟨346, true, (153977/1000000)⟩, ⟨34, true, (509413/1000000)⟩, ⟨346, true, (153967/1000000)⟩, ⟨78, true, (232563/1000000)⟩, ⟨18, true, (78219/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨16, true, (223433/1000000)⟩, ⟨46, true, (65643/250000)⟩, ⟨579, true, (59751/500000)⟩, ⟨346, true, (153977/1000000)⟩, ⟨78, true, (232563/1000000)⟩, ⟨37, true, (390881/1000000)⟩, ⟨248, true, (152191/1000000)⟩, ⟨48, true, (190867/1000000)⟩, ⟨38, true, (327047/1000000)⟩, ⟨68, true, (141047/1000000)⟩, ⟨358, true, (149507/1000000)⟩, ⟨27, true, (2609/25000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨234, false, (156527896707/250000000000)⟩, ⟨15, false, (19949111431/31250000000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 6, 10, 19, 20, 36, 37, 38, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [12, 23, 28, 30, 11, 5, 4], ⟨67, true, (102629/500000)⟩⟩, ⟨.polynomial 33, [38, 2, 4], ⟨34, true, (509549/1000000)⟩⟩, ⟨.polynomial 34, [39, 2, 27], ⟨13, true, (409433/1000000)⟩⟩, ⟨.polynomial 35, [40, 2, 27], ⟨37, true, (195629/500000)⟩⟩, ⟨.polynomial 36, [38, 35, 6], ⟨59, true, (152751/500000)⟩⟩, ⟨.polynomial 40, [2, 38, 13, 40, 22], ⟨18, true, (78243/250000)⟩⟩, ⟨.polynomial 0, [2, 39, 14, 40, 23], ⟨78, true, (232753/1000000)⟩⟩, ⟨.polynomial 5, [5, 32, 44, 34, 23], ⟨346, true, (38499/250000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (38499/250000)⟩, ⟨78, true, (232753/1000000)⟩, ⟨18, true, (78243/250000)⟩, ⟨59, true, (152751/500000)⟩, ⟨37, true, (195629/500000)⟩, ⟨13, true, (409433/1000000)⟩, ⟨34, true, (509549/1000000)⟩, ⟨67, true, (102629/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [6, 36, 34, 46, 15, 38, 23], ⟨246, true, (4493/31250)⟩⟩, ⟨.polynomial 28, [46, 10, 1], ⟨34, true, (7962/15625)⟩⟩, ⟨.polynomial 47, [40, 1, 2], ⟨234, true, (97693/250000)⟩⟩, ⟨.polynomial 48, [0], ⟨123, true, (97693/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [28, 37, 12, 49, 2, 39], ⟨346, true, (153999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [25, 36, 41, 43, 53, 3, 20], ⟨46, true, (26261/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [26, 37, 42, 44, 53, 11, 8], ⟨16, true, (111751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [27, 38, 43, 45, 26, 11, 8], ⟨67, true, (51349/250000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (51349/250000)⟩, ⟨16, true, (111751/500000)⟩, ⟨46, true, (26261/100000)⟩, ⟨346, true, (153999/1000000)⟩, ⟨123, true, (97693/250000)⟩, ⟨234, true, (97693/250000)⟩, ⟨34, true, (7962/15625)⟩, ⟨246, true, (4493/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [53, 2, 3], ⟨34, true, (509609/1000000)⟩⟩, ⟨.polynomial 34, [54, 2, 42], ⟨13, true, (204751/500000)⟩⟩, ⟨.polynomial 35, [55, 2, 42], ⟨37, true, (97849/250000)⟩⟩, ⟨.polynomial 40, [1, 52, 27, 54, 36], ⟨18, true, (313007/1000000)⟩⟩, ⟨.polynomial 0, [1, 53, 28, 54, 37], ⟨78, true, (232823/1000000)⟩⟩, ⟨.polynomial 5, [4, 46, 58, 48, 37], ⟨346, true, (30801/200000)⟩⟩, ⟨.polynomial 8, [10, 48, 51, 49, 35], ⟨138, true, (302021/1000000)⟩⟩, ⟨.polynomial 28, [60, 9, 1], ⟨34, true, (101923/200000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (101923/200000)⟩, ⟨138, true, (302021/1000000)⟩, ⟨346, true, (30801/200000)⟩, ⟨78, true, (232823/1000000)⟩, ⟨18, true, (313007/1000000)⟩, ⟨37, true, (97849/250000)⟩, ⟨13, true, (204751/500000)⟩, ⟨34, true, (509609/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [40, 49, 9, 61, 0, 51], ⟨346, true, (77003/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [39, 45, 57, 59, 33, 35, 2], ⟨378, true, (19759/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [38, 49, 54, 56, 66, 2, 33], ⟨46, true, (131311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [39, 50, 55, 57, 66, 9, 7], ⟨16, true, (27941/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [40, 51, 56, 58, 39, 9, 7], ⟨67, true, (205447/1000000)⟩⟩, ⟨.polynomial 33, [66, 2, 4], ⟨34, true, (127407/250000)⟩⟩, ⟨.polynomial 34, [67, 2, 55], ⟨13, true, (51191/125000)⟩⟩, ⟨.polynomial 35, [68, 2, 55], ⟨37, true, (391447/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (391447/1000000)⟩, ⟨13, true, (51191/125000)⟩, ⟨34, true, (127407/250000)⟩, ⟨67, true, (205447/1000000)⟩, ⟨16, true, (27941/125000)⟩, ⟨46, true, (131311/500000)⟩, ⟨378, true, (19759/100000)⟩, ⟨346, true, (77003/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨37, true, (391447/1000000)⟩, ⟨13, true, (51191/125000)⟩, ⟨34, true, (127407/250000)⟩, ⟨46, true, (131311/500000)⟩, ⟨378, true, (19759/100000)⟩, ⟨59, true, (152751/500000)⟩, ⟨248, true, (152191/1000000)⟩, ⟨48, true, (190867/1000000)⟩, ⟨38, true, (327047/1000000)⟩, ⟨68, true, (141047/1000000)⟩, ⟨27, true, (2609/25000)⟩, ⟨238, false, (382257007587/1000000000000)⟩, ⟨38, false, (64151326493/125000000000)⟩, ⟨13, false, (19949111431/31250000000)⟩, ⟨35, false, (214021/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (273759/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨58, true, (431534828271/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (89791143777/500000000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 5, 6, 27, 38, 39, 40, 41, 43, 44, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [1, 28, 8, 30, 14], ⟨18, true, (15651/50000)⟩⟩, ⟨.polynomial 0, [1, 29, 9, 30, 15], ⟨78, true, (232849/1000000)⟩⟩, ⟨.polynomial 5, [4, 23, 34, 25, 15], ⟨346, true, (19251/125000)⟩⟩, ⟨.polynomial 28, [35, 6, 0], ⟨34, true, (50963/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [15, 23, 28, 30, 39, 0, 11], ⟨46, true, (2101/8000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [16, 24, 29, 31, 39, 6, 4], ⟨16, true, (223537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [17, 25, 30, 32, 16, 6, 4], ⟨67, true, (102733/500000)⟩⟩, ⟨.polynomial 33, [39, 2, 4], ⟨34, true, (509633/1000000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (509633/1000000)⟩, ⟨67, true, (102733/500000)⟩, ⟨16, true, (223537/1000000)⟩, ⟨46, true, (2101/8000)⟩, ⟨34, true, (50963/100000)⟩, ⟨346, true, (19251/125000)⟩, ⟨78, true, (232849/1000000)⟩, ⟨18, true, (15651/50000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [40, 2, 29], ⟨13, true, (409537/1000000)⟩⟩, ⟨.polynomial 35, [41, 2, 29], ⟨37, true, (195733/500000)⟩⟩, ⟨.polynomial 0, [0, 38, 18, 39, 24], ⟨78, true, (116429/500000)⟩⟩, ⟨.polynomial 46, [3, 35, 33, 44, 18, 37, 23], ⟨246, true, (143791/1000000)⟩⟩, ⟨.polynomial 49, [2, 36, 16, 45, 1, 38, 24], ⟨267, true, (7447/50000)⟩⟩, ⟨.polynomial 50, [39, 0, 33], ⟨237, true, (16747/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [25, 33, 38, 40, 24, 4, 3], ⟨67, true, (205473/1000000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (205473/1000000)⟩, ⟨237, true, (16747/50000)⟩, ⟨267, true, (7447/50000)⟩, ⟨246, true, (143791/1000000)⟩, ⟨78, true, (116429/500000)⟩, ⟨37, true, (195733/500000)⟩, ⟨13, true, (409537/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-327047/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-409537/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-152751/500000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-152191/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-16747/50000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-205473/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-141047/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-143791/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-195733/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (327047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((327047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨13, true, (409537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((409537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (152751/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((152751/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (152191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((152191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨237, true, (16747/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((16747/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (205473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((205473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (141047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((141047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (143791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((143791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (195733/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((195733/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((136899/1000000),(204441/1000000)), ((130869/1000000),(72307/500000)), ((360669/500000),(18367/25000)), ((419651/500000),(211883/250000)), ((351721/500000),(18367/25000)), ((77999/100000),(211883/250000)), ((547357/1000000),(561387/1000000)), ((3851/25000),(40719/250000)), ((159557/1000000),(429713/1000000)), ((546067/1000000),(771371/1000000)), ((190829/200000),1), ((101113/200000),(522347/1000000)), ((130869/1000000),(31191/200000)), ((107827/125000),1)]

def box0 : Box := [((31789/250000),(19723/50000)), ((124717/1000000),(161139/500000)), ((360669/500000),(214021/250000)), ((273759/500000),(214021/250000)), ((273697/500000),(214021/250000)), ((30277/50000),(218211/250000)), ((23887/62500),(606791/1000000)), ((145649/1000000),(36537/100000)), ((121/800),(231663/500000)), ((220127/500000),(388689/500000)), ((898243/1000000),1), ((381477/1000000),(522661/1000000)), ((124717/1000000),(506077/1000000)), ((107827/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(276823/1000000)⟩, ⟨1,2,true,(360669/500000)⟩, ⟨1,13,true,(107827/125000)⟩, ⟨2,0,false,(19723/50000)⟩, ⟨2,5,true,(30277/50000)⟩, ⟨3,12,false,(506077/1000000)⟩, ⟨4,1,false,(161139/500000)⟩, ⟨4,11,true,(381477/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31789/250000),(19723/50000)), ((124717/1000000),(161139/500000)), ((360669/500000),(804049/1000000)), ((357607/500000),(214021/250000)), ((273697/500000),(408977/500000)), ((30277/50000),(865847/1000000)), ((23887/62500),(561387/1000000)), ((145649/1000000),(36537/100000)), ((121/800),(231663/500000)), ((220127/500000),(388689/500000)), ((190829/200000),1), ((381477/1000000),(522347/1000000)), ((124717/1000000),(506077/1000000)), ((107827/125000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(555353/1000000)⟩, ⟨6,2,false,(804049/1000000)⟩, ⟨6,3,true,(357607/500000)⟩, ⟨6,10,true,(190829/200000)⟩, ⟨6,11,false,(522347/1000000)⟩, ⟨7,4,false,(408977/500000)⟩, ⟨8,5,false,(865847/1000000)⟩, ⟨9,6,false,(561387/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31789/250000),(19723/50000)), ((124717/1000000),(161139/500000)), ((360669/500000),(804049/1000000)), ((357607/500000),(214021/250000)), ((273697/500000),(408977/500000)), ((30277/50000),(865847/1000000)), ((23887/62500),(561387/1000000)), ((3851/25000),(40651/125000)), ((159557/1000000),(429713/1000000)), ((498147/1000000),(771371/1000000)), ((190829/200000),1), ((381477/1000000),(522347/1000000)), ((124717/1000000),(506077/1000000)), ((107827/125000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(42327/125000)⟩, ⟨10,9,true,(493043/1000000)⟩, ⟨11,9,true,(498147/1000000)⟩, ⟨12,8,false,(429713/1000000)⟩, ⟨13,9,false,(771371/1000000)⟩, ⟨14,7,true,(3851/25000)⟩, ⟨15,7,false,(40651/125000)⟩, ⟨16,8,true,(159557/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31789/250000),(19723/50000)), ((124717/1000000),(72307/500000)), ((360669/500000),(804049/1000000)), ((357607/500000),(214021/250000)), ((273697/500000),(408977/500000)), ((30277/50000),(865847/1000000)), ((547357/1000000),(561387/1000000)), ((3851/25000),(40719/250000)), ((159557/1000000),(429713/1000000)), ((546067/1000000),(771371/1000000)), ((190829/200000),1), ((101113/200000),(522347/1000000)), ((124717/1000000),(506077/1000000)), ((107827/125000),1)]
def cutGroup3 : List Cut := [⟨17,1,false,(260331/1000000)⟩, ⟨17,6,true,(18007/40000)⟩, ⟨17,7,false,(262813/1000000)⟩, ⟨18,1,false,(72307/500000)⟩, ⟨18,6,true,(547357/1000000)⟩, ⟨18,7,false,(40719/250000)⟩, ⟨18,11,true,(101113/200000)⟩, ⟨19,9,true,(546067/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((136899/1000000),(19723/50000)), ((124717/1000000),(72307/500000)), ((360669/500000),(18367/25000)), ((419651/500000),(211883/250000)), ((351721/500000),(18367/25000)), ((357607/500000),(865847/1000000)), ((547357/1000000),(561387/1000000)), ((3851/25000),(40719/250000)), ((159557/1000000),(429713/1000000)), ((546067/1000000),(771371/1000000)), ((190829/200000),1), ((101113/200000),(522347/1000000)), ((124717/1000000),(506077/1000000)), ((107827/125000),1)]
def cutGroup4 : List Cut := [⟨20,5,true,(357607/500000)⟩, ⟨21,4,false,(804049/1000000)⟩, ⟨22,0,true,(136899/1000000)⟩, ⟨23,2,false,(18367/25000)⟩, ⟨23,3,true,(419651/500000)⟩, ⟨24,4,false,(18367/25000)⟩, ⟨25,3,false,(211883/250000)⟩, ⟨25,4,true,(351721/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨25,12,false,(31191/200000)⟩, ⟨26,5,false,(211883/250000)⟩, ⟨27,0,false,(251207/1000000)⟩, ⟨27,5,true,(91653/125000)⟩, ⟨27,12,true,(130869/1000000)⟩, ⟨28,0,false,(204441/1000000)⟩, ⟨28,1,true,(130869/1000000)⟩, ⟨28,5,true,(77999/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor29.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor29 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBPR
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_false p hbox hs hstate25


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmppmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmppmp
