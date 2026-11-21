module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmmmp

/-! The scalar contradiction of the HA/RE route Rpmpmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmmpm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-95873389461/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-13831320121/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-50423852787/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-6119586973/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((11029161919/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-40834964253/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-57440832229/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-58584931897/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-158591/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4522698477/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2977054047/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-35095670209/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((72859446567/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (369879531387/500000000000)⟩, ⟨135, false, (173457537431/200000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨59, false, (25240900059/40000000000)⟩, ⟨58, false, (35037/40000)⟩, ⟨15, false, (40244956077/62500000000)⟩, ⟨48, false, (369063/500000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨29, false, (93177238961/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (208252551103/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨349, true, (1924429687/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (71579861571/200000000000)⟩, ⟨249, true, (178237454209/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (24261856533/125000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (369879531387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((369879531387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (173457537431/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((173457537431/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (216565591603/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((216565591603/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (233251/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((233251/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (470274328919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((470274328919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (405211802501/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((405211802501/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (12924217197/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((12924217197/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17396457707/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17396457707/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (652764827361/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((652764827361/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (749523/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((749523/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (646239480123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((646239480123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (35037/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((35037/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (25240900059/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((25240900059/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (35037/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((35037/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (40244956077/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((40244956077/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (369063/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((369063/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (46677/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((46677/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (329491953389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329491953389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2060295587/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2060295587/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (637467789/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((637467789/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (93177238961/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((93177238961/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (208252551103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-208252551103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (33434408397/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-33434408397/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (266749/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-266749/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (1924429687/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-1924429687/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4185485389/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4185485389/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (71579861571/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-71579861571/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (178237454209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-178237454209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (110445365617/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-110445365617/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (24261856533/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-24261856533/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (266749/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-266749/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (4032045423/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-4032045423/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (480249/250000)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,2,8,9⟩
def clause : Clause := [[(-1,[25, 589]), (1,[58, 259]), (-1,[59, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (277/500) (38/125) (480249/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (277/500) (1924429687/6250000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (1924429687/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-1924429687/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 23, 21], ⟨158, true, (98563/250000)⟩⟩, ⟨.polynomial 1, [65, 56, 62, 61, 19], ⟨25, true, (3314/15625)⟩⟩, ⟨.polynomial 2, [53, 37, 52, 42, 4], ⟨235, true, (261683/1000000)⟩⟩, ⟨.polynomial 3, [54, 37, 0, 41, 6], ⟨237, true, (26947/250000)⟩⟩, ⟨.polynomial 4, [55, 34, 52, 44, 6], ⟨245, true, (22093/100000)⟩⟩, ⟨.polynomial 5, [53, 43, 52, 44, 15], ⟨147, true, (156569/1000000)⟩⟩, ⟨.polynomial 6, [66, 33, 61, 46, 23], ⟨359, true, (193413/1000000)⟩⟩, ⟨.polynomial 7, [55, 39, 51, 46, 15], ⟨146, true, (155003/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (155003/1000000)⟩, ⟨359, true, (193413/1000000)⟩, ⟨147, true, (156569/1000000)⟩, ⟨245, true, (22093/100000)⟩, ⟨237, true, (26947/250000)⟩, ⟨235, true, (261683/1000000)⟩, ⟨25, true, (3314/15625)⟩, ⟨158, true, (98563/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 40, 52, 43, 16], ⟨156, true, (63499/500000)⟩⟩, ⟨.polynomial 9, [59, 33, 51, 44, 14], ⟨139, true, (674/3125)⟩⟩, ⟨.polynomial 10, [60, 66, 42, 8, 54, 70, 24], ⟨236, true, (7399/50000)⟩⟩, ⟨.polynomial 11, [43, 66, 33, 71, 1, 67, 25], ⟨369, true, (148497/1000000)⟩⟩, ⟨.polynomial 12, [9, 66, 47, 75, 62, 68, 17], ⟨36, true, (123267/1000000)⟩⟩, ⟨.polynomial 13, [53, 67, 43, 0, 52, 69, 14], ⟨46, true, (106373/1000000)⟩⟩, ⟨.polynomial 14, [54, 57, 44, 10, 49, 61, 16], ⟨257, true, (81887/500000)⟩⟩, ⟨.polynomial 15, [13, 47, 71, 65, 78, 50, 34], ⟨256, true, (72987/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (72987/500000)⟩, ⟨257, true, (81887/500000)⟩, ⟨46, true, (106373/1000000)⟩, ⟨36, true, (123267/1000000)⟩, ⟨369, true, (148497/1000000)⟩, ⟨236, true, (7399/50000)⟩, ⟨139, true, (674/3125)⟩, ⟨156, true, (63499/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 6, 68, 51, 71, 48, 35], ⟨569, true, (36621/250000)⟩⟩, ⟨.polynomial 17, [81, 46, 77, 64, 15, 55, 26], ⟨47, true, (104051/1000000)⟩⟩, ⟨.polynomial 18, [78, 39, 75, 49, 77, 41, 19], ⟨78, true, (58521/500000)⟩⟩, ⟨.polynomial 19, [70, 40, 67, 50, 69, 45, 21], ⟨278, true, (119191/1000000)⟩⟩, ⟨.polynomial 20, [7, 72, 8], ⟨39, true, (91191/250000)⟩⟩, ⟨.polynomial 21, [77, 73, 4], ⟨59, true, (83121/250000)⟩⟩, ⟨.polynomial 22, [18, 69, 60], ⟨234, true, (73447/250000)⟩⟩, ⟨.polynomial 23, [12, 67, 55], ⟨123, true, (16699/50000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (16699/50000)⟩, ⟨234, true, (73447/250000)⟩, ⟨59, true, (83121/250000)⟩, ⟨39, true, (91191/250000)⟩, ⟨278, true, (119191/1000000)⟩, ⟨78, true, (58521/500000)⟩, ⟨47, true, (104051/1000000)⟩, ⟨569, true, (36621/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 68, 15], ⟨125, true, (91493/250000)⟩⟩, ⟨.polynomial 25, [10, 5, 48], ⟨258, true, (75193/200000)⟩⟩, ⟨.polynomial 26, [4, 46], ⟨259, true, (90533/500000)⟩⟩, ⟨.polynomial 27, [67], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [48, 69, 80, 91, 88, 25, 21], ⟨356, true, (17183/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [45, 21, 83, 15, 93, 6, 5], ⟨236, true, (76163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [45, 56, 11, 12, 94, 7, 79], ⟨237, true, (62419/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [43, 14, 83, 87, 91, 10], ⟨36, true, (26477/200000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (26477/200000)⟩, ⟨237, true, (62419/500000)⟩, ⟨236, true, (76163/500000)⟩, ⟨356, true, (17183/62500)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (90533/500000)⟩, ⟨258, true, (75193/200000)⟩, ⟨125, true, (91493/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [42, 70, 79, 1, 30, 92, 90], ⟨57, true, (30691/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [43, 71, 80, 2, 8, 68, 63], ⟨157, true, (224687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [42, 66, 78, 4, 29, 74, 64], ⟨456, true, (33371/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [43, 67, 79, 5, 10, 70], ⟨156, true, (32037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [44, 68, 80, 6, 10, 69, 35], ⟨568, true, (319709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [45, 69, 81, 7, 17, 68, 58], ⟨678, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [44, 64, 18, 85, 22, 3, 1], ⟨567, true, (43707/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 61, 80, 83, 16, 78, 75], ⟨346, true, (86107/250000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (86107/250000)⟩, ⟨567, true, (43707/250000)⟩, ⟨678, true, (96731/1000000)⟩, ⟨568, true, (319709/1000000)⟩, ⟨156, true, (32037/250000)⟩, ⟨456, true, (33371/200000)⟩, ⟨157, true, (224687/1000000)⟩, ⟨57, true, (30691/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (86107/250000)⟩, ⟨567, true, (43707/250000)⟩, ⟨678, true, (96731/1000000)⟩, ⟨156, true, (32037/250000)⟩, ⟨157, true, (224687/1000000)⟩, ⟨57, true, (30691/125000)⟩, ⟨36, true, (26477/200000)⟩, ⟨236, true, (76163/500000)⟩, ⟨356, true, (17183/62500)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (90533/500000)⟩, ⟨125, true, (91493/250000)⟩, ⟨123, true, (16699/50000)⟩, ⟨234, true, (73447/250000)⟩, ⟨59, true, (83121/250000)⟩, ⟨78, true, (58521/500000)⟩, ⟨256, true, (72987/500000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨147, true, (156569/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨59, false, (25240900059/40000000000)⟩, ⟨58, false, (35037/40000)⟩, ⟨15, false, (40244956077/62500000000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨29, false, (93177238961/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (178237454209/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 24, 32, 34, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 92, 93, 94, 96, 100, 101, 102, 103, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [21, 44, 49, 52, 12, 60, 11], ⟨127, true, (191933/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [20, 39, 42, 19, 14, 13, 62], ⟨237, true, (148537/1000000)⟩⟩, ⟨.polynomial 28, [14, 24], ⟨239, true, (252219/1000000)⟩⟩, ⟨.polynomial 29, [9, 67, 50], ⟨13, true, (63677/200000)⟩⟩, ⟨.polynomial 30, [69, 68, 7], ⟨15, true, (78537/250000)⟩⟩, ⟨.polynomial 31, [10, 20, 44], ⟨58, true, (45557/100000)⟩⟩, ⟨.polynomial 32, [4, 65, 58], ⟨234, true, (334537/1000000)⟩⟩, ⟨.polynomial 33, [14, 64, 54], ⟨123, true, (169163/500000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (169163/500000)⟩, ⟨234, true, (334537/1000000)⟩, ⟨58, true, (45557/100000)⟩, ⟨15, true, (78537/250000)⟩, ⟨13, true, (63677/200000)⟩, ⟨239, true, (252219/1000000)⟩, ⟨237, true, (148537/1000000)⟩, ⟨127, true, (191933/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [24, 65, 11], ⟨125, true, (183561/500000)⟩⟩, ⟨.polynomial 0, [13, 48, 47], ⟨158, true, (410687/1000000)⟩⟩, ⟨.polynomial 35, [11, 49, 12], ⟨568, true, (364559/1000000)⟩⟩, ⟨.polynomial 1, [81, 25, 78, 77, 46], ⟨25, true, (54533/250000)⟩⟩, ⟨.polynomial 2, [5, 62, 4, 66, 32], ⟨235, true, (157497/500000)⟩⟩, ⟨.polynomial 36, [5, 61, 74, 63, 40], ⟨138, true, (192133/1000000)⟩⟩, ⟨.polynomial 4, [7, 59, 74, 68, 34], ⟨245, true, (3586/15625)⟩⟩, ⟨.polynomial 37, [81, 60, 10, 69, 24], ⟨45, true, (220521/1000000)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (220521/1000000)⟩, ⟨245, true, (3586/15625)⟩, ⟨138, true, (192133/1000000)⟩, ⟨235, true, (157497/500000)⟩, ⟨25, true, (54533/250000)⟩, ⟨568, true, (364559/1000000)⟩, ⟨158, true, (410687/1000000)⟩, ⟨125, true, (183561/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [82, 58, 30, 70, 50], ⟨359, true, (216057/1000000)⟩⟩, ⟨.polynomial 38, [11, 59, 31, 60, 51], ⟨589, true, (22243/200000)⟩⟩, ⟨.polynomial 9, [10, 58, 74, 68, 41], ⟨139, true, (27811/125000)⟩⟩, ⟨.polynomial 39, [72, 59, 0, 64, 28], ⟨149, true, (110373/1000000)⟩⟩, ⟨.polynomial 10, [12, 85, 67, 8, 77, 86, 52], ⟨236, true, (7871/50000)⟩⟩, ⟨.polynomial 12, [8, 85, 71, 90, 13, 86, 44], ⟨36, true, (136193/1000000)⟩⟩, ⟨.polynomial 13, [76, 86, 67, 0, 75, 87, 31], ⟨46, true, (130353/1000000)⟩⟩, ⟨.polynomial 40, [73, 85, 70, 37, 31, 86, 58], ⟨156, true, (128749/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (128749/1000000)⟩, ⟨46, true, (130353/1000000)⟩, ⟨36, true, (136193/1000000)⟩, ⟨236, true, (7871/50000)⟩, ⟨149, true, (110373/1000000)⟩, ⟨139, true, (27811/125000)⟩, ⟨589, true, (22243/200000)⟩, ⟨359, true, (216057/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [78, 23, 69, 22, 74, 83, 44], ⟨257, true, (203839/1000000)⟩⟩, ⟨.polynomial 41, [15, 22, 11, 35, 73, 81, 34], ⟨289, true, (299879/1000000)⟩⟩, ⟨.polynomial 16, [91, 7, 88, 76, 40, 73, 62], ⟨569, true, (77537/500000)⟩⟩, ⟨.polynomial 42, [7, 6, 83, 27, 85, 74, 52], ⟨369, true, (33713/200000)⟩⟩, ⟨.polynomial 43, [96, 1, 2, 93, 95, 17, 57], ⟨256, true, (41451/250000)⟩⟩, ⟨.polynomial 18, [95, 67, 24, 75, 25, 68, 38], ⟨78, true, (150403/1000000)⟩⟩, ⟨.polynomial 44, [17, 68, 21, 76, 22, 69, 39], ⟨278, true, (16453/125000)⟩⟩, ⟨.polynomial 20, [9, 93, 3], ⟨39, true, (198879/500000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (198879/500000)⟩, ⟨278, true, (16453/125000)⟩, ⟨78, true, (150403/1000000)⟩, ⟨256, true, (41451/250000)⟩, ⟨369, true, (33713/200000)⟩, ⟨569, true, (77537/500000)⟩, ⟨289, true, (299879/1000000)⟩, ⟨257, true, (203839/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [97, 94, 5], ⟨59, true, (170537/500000)⟩⟩, ⟨.polynomial 23, [12, 90, 80], ⟨123, true, (17171/50000)⟩⟩, ⟨.polynomial 24, [5, 91, 10], ⟨125, true, (387553/1000000)⟩⟩, ⟨.polynomial 25, [10, 4, 74], ⟨258, true, (428463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 91, 98, 105, 102, 23, 19], ⟨356, true, (149587/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 84, 101, 15, 7, 83, 75], ⟨678, true, (50589/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [71, 55, 102, 15, 108, 31, 4], ⟨236, true, (83393/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 12, 101, 104, 105, 7], ⟨36, true, (4289/31250)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (4289/31250)⟩, ⟨236, true, (83393/500000)⟩, ⟨678, true, (50589/500000)⟩, ⟨356, true, (149587/500000)⟩, ⟨258, true, (428463/1000000)⟩, ⟨125, true, (387553/1000000)⟩, ⟨123, true, (17171/50000)⟩, ⟨59, true, (170537/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨36, true, (4289/31250)⟩, ⟨236, true, (83393/500000)⟩, ⟨678, true, (50589/500000)⟩, ⟨356, true, (149587/500000)⟩, ⟨258, true, (428463/1000000)⟩, ⟨125, true, (387553/1000000)⟩, ⟨123, true, (17171/50000)⟩, ⟨59, true, (170537/500000)⟩, ⟨278, true, (16453/125000)⟩, ⟨78, true, (150403/1000000)⟩, ⟨256, true, (41451/250000)⟩, ⟨46, true, (130353/1000000)⟩, ⟨589, true, (22243/200000)⟩, ⟨45, true, (220521/1000000)⟩, ⟨245, true, (3586/15625)⟩, ⟨25, true, (54533/250000)⟩, ⟨568, true, (364559/1000000)⟩, ⟨234, true, (334537/1000000)⟩, ⟨237, true, (148537/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨147, true, (156569/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 17, 22, 24, 25, 28, 29, 33, 38, 49, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [31, 52, 58, 18, 15, 65, 13], ⟨57, true, (52813/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [32, 53, 59, 19, 6, 51, 46], ⟨157, true, (227793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [31, 49, 59, 3, 16, 56, 47], ⟨456, true, (168077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [32, 50, 60, 4, 8, 53], ⟨156, true, (65611/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [31, 45, 12, 62, 14, 1, 20], ⟨567, true, (19487/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [29, 49, 54, 57, 11, 64, 10], ⟨127, true, (78769/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [28, 44, 47, 27, 23, 12, 66], ⟨237, true, (154847/1000000)⟩⟩, ⟨.polynomial 28, [13, 32], ⟨239, true, (64837/250000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (64837/250000)⟩, ⟨237, true, (154847/1000000)⟩, ⟨127, true, (78769/200000)⟩, ⟨567, true, (19487/100000)⟩, ⟨156, true, (65611/500000)⟩, ⟨456, true, (168077/1000000)⟩, ⟨157, true, (227793/1000000)⟩, ⟨57, true, (52813/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [8, 71, 55], ⟨13, true, (20203/62500)⟩⟩, ⟨.polynomial 30, [73, 72, 5], ⟨15, true, (158611/500000)⟩⟩, ⟨.polynomial 31, [9, 19, 49], ⟨58, true, (126867/250000)⟩⟩, ⟨.polynomial 32, [4, 69, 63], ⟨234, true, (340847/1000000)⟩⟩, ⟨.polynomial 33, [13, 69, 59], ⟨123, true, (176393/500000)⟩⟩, ⟨.polynomial 34, [23, 70, 9], ⟨125, true, (195013/500000)⟩⟩, ⟨.polynomial 0, [12, 53, 52], ⟨158, true, (413793/1000000)⟩⟩, ⟨.polynomial 35, [10, 54, 17], ⟨568, true, (48631/125000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (48631/125000)⟩, ⟨158, true, (413793/1000000)⟩, ⟨125, true, (195013/500000)⟩, ⟨123, true, (176393/500000)⟩, ⟨234, true, (340847/1000000)⟩, ⟨58, true, (126867/250000)⟩, ⟨15, true, (158611/500000)⟩, ⟨13, true, (20203/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [85, 23, 82, 81, 52], ⟨25, true, (219101/1000000)⟩⟩, ⟨.polynomial 2, [5, 67, 4, 71, 40], ⟨235, true, (323537/1000000)⟩⟩, ⟨.polynomial 36, [5, 66, 78, 68, 48], ⟨138, true, (39503/200000)⟩⟩, ⟨.polynomial 4, [7, 64, 78, 73, 42], ⟨245, true, (230479/1000000)⟩⟩, ⟨.polynomial 45, [3, 32, 27, 24, 53], ⟨259, true, (6083/31250)⟩⟩, ⟨.polynomial 37, [86, 66, 11, 75, 40], ⟨45, true, (221711/1000000)⟩⟩, ⟨.polynomial 38, [11, 64, 29, 65, 57], ⟨589, true, (119751/1000000)⟩⟩, ⟨.polynomial 9, [10, 63, 79, 73, 49], ⟨139, true, (56037/250000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (56037/250000)⟩, ⟨589, true, (119751/1000000)⟩, ⟨45, true, (221711/1000000)⟩, ⟨259, true, (6083/31250)⟩, ⟨245, true, (230479/1000000)⟩, ⟨138, true, (39503/200000)⟩, ⟨235, true, (323537/1000000)⟩, ⟨25, true, (219101/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 46, [12, 87, 77, 92, 11, 35, 52], ⟨36, true, (4581/31250)⟩⟩, ⟨.polynomial 13, [79, 88, 70, 0, 78, 89, 44], ⟨46, true, (66141/500000)⟩⟩, ⟨.polynomial 40, [76, 87, 73, 33, 29, 88, 62], ⟨156, true, (66227/500000)⟩⟩, ⟨.polynomial 14, [81, 21, 72, 20, 77, 85, 50], ⟨257, true, (52007/250000)⟩⟩, ⟨.polynomial 41, [13, 20, 9, 7, 76, 84, 47], ⟨289, true, (310131/1000000)⟩⟩, ⟨.polynomial 16, [93, 5, 90, 79, 36, 76, 66], ⟨569, true, (31307/200000)⟩⟩, ⟨.polynomial 47, [80, 88, 16, 82, 17, 74, 60], ⟨147, true, (158363/1000000)⟩⟩, ⟨.polynomial 43, [98, 1, 2, 95, 97, 15, 63], ⟨256, true, (174861/1000000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (174861/1000000)⟩, ⟨147, true, (158363/1000000)⟩, ⟨569, true, (31307/200000)⟩, ⟨289, true, (310131/1000000)⟩, ⟨257, true, (52007/250000)⟩, ⟨156, true, (66227/500000)⟩, ⟨46, true, (66141/500000)⟩, ⟨36, true, (4581/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (174861/1000000)⟩, ⟨147, true, (158363/1000000)⟩, ⟨569, true, (31307/200000)⟩, ⟨257, true, (52007/250000)⟩, ⟨156, true, (66227/500000)⟩, ⟨46, true, (66141/500000)⟩, ⟨36, true, (4581/31250)⟩, ⟨589, true, (119751/1000000)⟩, ⟨45, true, (221711/1000000)⟩, ⟨245, true, (230479/1000000)⟩, ⟨235, true, (323537/1000000)⟩, ⟨25, true, (219101/1000000)⟩, ⟨568, true, (48631/125000)⟩, ⟨125, true, (195013/500000)⟩, ⟨123, true, (176393/500000)⟩, ⟨234, true, (340847/1000000)⟩, ⟨15, true, (158611/500000)⟩, ⟨13, true, (20203/62500)⟩, ⟨237, true, (154847/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 19, 20, 22, 23, 25, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [63, 37, 16, 45, 17, 38, 19], ⟨78, true, (151427/1000000)⟩⟩, ⟨.polynomial 44, [11, 38, 14, 46, 15, 39, 20], ⟨278, true, (27509/200000)⟩⟩, ⟨.polynomial 48, [8, 63, 48], ⟨13, true, (20787/62500)⟩⟩, ⟨.polynomial 21, [65, 63, 5], ⟨59, true, (68507/200000)⟩⟩, ⟨.polynomial 24, [4, 60, 8], ⟨125, true, (80063/200000)⟩⟩, ⟨.polynomial 25, [8, 3, 43], ⟨258, true, (438573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [42, 52, 67, 12, 5, 51, 43], ⟨678, true, (25331/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [40, 27, 68, 12, 74, 22, 21], ⟨236, true, (169877/1000000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (169877/1000000)⟩, ⟨678, true, (25331/250000)⟩, ⟨258, true, (438573/1000000)⟩, ⟨125, true, (80063/200000)⟩, ⟨59, true, (68507/200000)⟩, ⟨13, true, (20787/62500)⟩, ⟨278, true, (27509/200000)⟩, ⟨78, true, (151427/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [38, 59, 65, 26, 19, 71, 16], ⟨57, true, (264971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [39, 60, 66, 27, 4, 58, 53], ⟨157, true, (229629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [38, 56, 66, 2, 19, 63, 54], ⟨456, true, (21027/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [39, 57, 67, 3, 6, 60], ⟨156, true, (133041/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [38, 52, 10, 69, 12, 1, 24], ⟨567, true, (200953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [36, 56, 61, 64, 27, 71, 8], ⟨127, true, (20101/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [35, 51, 54, 15, 29, 28, 73], ⟨237, true, (156817/1000000)⟩⟩, ⟨.polynomial 28, [29, 39], ⟨239, true, (266421/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (266421/1000000)⟩, ⟨237, true, (156817/1000000)⟩, ⟨127, true, (20101/50000)⟩, ⟨567, true, (200953/1000000)⟩, ⟨156, true, (133041/1000000)⟩, ⟨456, true, (21027/125000)⟩, ⟨157, true, (229629/1000000)⟩, ⟨57, true, (264971/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [78, 77, 4], ⟨15, true, (319041/1000000)⟩⟩, ⟨.polynomial 31, [8, 16, 55], ⟨58, true, (254699/500000)⟩⟩, ⟨.polynomial 32, [3, 75, 69], ⟨234, true, (342817/1000000)⟩⟩, ⟨.polynomial 33, [11, 75, 65], ⟨123, true, (355877/1000000)⟩⟩, ⟨.polynomial 34, [20, 76, 8], ⟨125, true, (200451/500000)⟩⟩, ⟨.polynomial 0, [11, 59, 58], ⟨158, true, (415629/1000000)⟩⟩, ⟨.polynomial 35, [9, 60, 15], ⟨568, true, (395277/1000000)⟩⟩, ⟨.polynomial 1, [90, 19, 87, 86, 58], ⟨25, true, (109633/500000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (109633/500000)⟩, ⟨568, true, (395277/1000000)⟩, ⟨158, true, (415629/1000000)⟩, ⟨125, true, (200451/500000)⟩, ⟨123, true, (355877/1000000)⟩, ⟨234, true, (342817/1000000)⟩, ⟨58, true, (254699/500000)⟩, ⟨15, true, (319041/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [5, 73, 4, 77, 46], ⟨235, true, (162873/500000)⟩⟩, ⟨.polynomial 36, [5, 72, 84, 74, 54], ⟨138, true, (99333/500000)⟩⟩, ⟨.polynomial 4, [7, 70, 84, 79, 48], ⟨245, true, (230783/1000000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 59], ⟨259, true, (100741/500000)⟩⟩, ⟨.polynomial 37, [91, 72, 11, 81, 47], ⟨45, true, (111207/500000)⟩⟩, ⟨.polynomial 38, [11, 70, 25, 71, 63], ⟨589, true, (12023/100000)⟩⟩, ⟨.polynomial 8, [9, 76, 86, 79, 58], ⟨156, true, (33281/250000)⟩⟩, ⟨.polynomial 9, [11, 70, 86, 80, 56], ⟨139, true, (112251/500000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (112251/500000)⟩, ⟨156, true, (33281/250000)⟩, ⟨589, true, (12023/100000)⟩, ⟨45, true, (111207/500000)⟩, ⟨259, true, (100741/500000)⟩, ⟨245, true, (230783/1000000)⟩, ⟨138, true, (99333/500000)⟩, ⟨235, true, (162873/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [13, 93, 84, 98, 12, 37, 59], ⟨36, true, (29611/200000)⟩⟩, ⟨.polynomial 13, [86, 94, 77, 0, 85, 95, 52], ⟨46, true, (66277/500000)⟩⟩, ⟨.polynomial 14, [87, 20, 78, 19, 83, 91, 56], ⟨257, true, (42193/200000)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 82, 90, 54], ⟨289, true, (15853/50000)⟩⟩, ⟨.polynomial 16, [98, 4, 96, 85, 32, 82, 72], ⟨569, true, (156793/1000000)⟩⟩, ⟨.polynomial 47, [86, 94, 16, 88, 17, 80, 66], ⟨147, true, (5003/31250)⟩⟩, ⟨.polynomial 43, [103, 1, 2, 100, 102, 15, 69], ⟨256, true, (17761/100000)⟩⟩, ⟨.polynomial 18, [102, 76, 22, 84, 36, 77, 58], ⟨78, true, (152867/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (152867/1000000)⟩, ⟨256, true, (17761/100000)⟩, ⟨147, true, (5003/31250)⟩, ⟨569, true, (156793/1000000)⟩, ⟨289, true, (15853/50000)⟩, ⟨257, true, (42193/200000)⟩, ⟨46, true, (66277/500000)⟩, ⟨36, true, (29611/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨78, true, (152867/1000000)⟩, ⟨256, true, (17761/100000)⟩, ⟨147, true, (5003/31250)⟩, ⟨569, true, (156793/1000000)⟩, ⟨257, true, (42193/200000)⟩, ⟨46, true, (66277/500000)⟩, ⟨36, true, (29611/200000)⟩, ⟨156, true, (33281/250000)⟩, ⟨589, true, (12023/100000)⟩, ⟨45, true, (111207/500000)⟩, ⟨245, true, (230783/1000000)⟩, ⟨235, true, (162873/500000)⟩, ⟨25, true, (109633/500000)⟩, ⟨568, true, (395277/1000000)⟩, ⟨125, true, (200451/500000)⟩, ⟨123, true, (355877/1000000)⟩, ⟨234, true, (342817/1000000)⟩, ⟨237, true, (156817/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 25, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [11, 36, 14, 44, 15, 37, 18], ⟨278, true, (8727/62500)⟩⟩, ⟨.polynomial 48, [7, 61, 46], ⟨13, true, (66811/200000)⟩⟩, ⟨.polynomial 21, [63, 61, 5], ⟨59, true, (342793/1000000)⟩⟩, ⟨.polynomial 24, [4, 58, 10], ⟨125, true, (201867/500000)⟩⟩, ⟨.polynomial 25, [8, 3, 41], ⟨258, true, (443597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [40, 50, 65, 11, 5, 49, 41], ⟨678, true, (101529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 25, 66, 11, 72, 22, 21], ⟨236, true, (85383/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [36, 57, 63, 24, 19, 69, 16], ⟨57, true, (1061/4000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (1061/4000)⟩, ⟨236, true, (85383/500000)⟩, ⟨678, true, (101529/1000000)⟩, ⟨258, true, (443597/1000000)⟩, ⟨125, true, (201867/500000)⟩, ⟨59, true, (342793/1000000)⟩, ⟨13, true, (66811/200000)⟩, ⟨278, true, (8727/62500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [37, 58, 64, 25, 4, 56, 51], ⟨157, true, (230121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [36, 54, 64, 2, 19, 61, 52], ⟨456, true, (168259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [37, 55, 65, 3, 6, 58], ⟨156, true, (16691/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [36, 50, 10, 67, 12, 1, 24], ⟨567, true, (50569/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [34, 54, 59, 62, 27, 69, 8], ⟨127, true, (404561/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 49, 52, 15, 29, 28, 71], ⟨237, true, (78727/500000)⟩⟩, ⟨.polynomial 28, [29, 37], ⟨239, true, (53751/200000)⟩⟩, ⟨.polynomial 30, [76, 75, 4], ⟨15, true, (39941/125000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (39941/125000)⟩, ⟨239, true, (53751/200000)⟩, ⟨237, true, (78727/500000)⟩, ⟨127, true, (404561/1000000)⟩, ⟨567, true, (50569/250000)⟩, ⟨156, true, (16691/125000)⟩, ⟨456, true, (168259/1000000)⟩, ⟨157, true, (230121/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [8, 16, 53], ⟨58, true, (511117/1000000)⟩⟩, ⟨.polynomial 32, [3, 73, 67], ⟨234, true, (171727/500000)⟩⟩, ⟨.polynomial 33, [11, 73, 63], ⟨123, true, (178383/500000)⟩⟩, ⟨.polynomial 34, [20, 74, 8], ⟨125, true, (202069/500000)⟩⟩, ⟨.polynomial 0, [11, 57, 56], ⟨158, true, (416121/1000000)⟩⟩, ⟨.polynomial 35, [9, 58, 15], ⟨568, true, (79361/200000)⟩⟩, ⟨.polynomial 1, [88, 19, 85, 84, 56], ⟨25, true, (43859/200000)⟩⟩, ⟨.polynomial 2, [5, 71, 4, 75, 44], ⟨235, true, (13057/40000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (13057/40000)⟩, ⟨25, true, (43859/200000)⟩, ⟨568, true, (79361/200000)⟩, ⟨158, true, (416121/1000000)⟩, ⟨125, true, (202069/500000)⟩, ⟨123, true, (178383/500000)⟩, ⟨234, true, (171727/500000)⟩, ⟨58, true, (511117/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [5, 70, 82, 72, 52], ⟨138, true, (198997/1000000)⟩⟩, ⟨.polynomial 4, [7, 68, 82, 77, 46], ⟨245, true, (230881/1000000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 57], ⟨259, true, (101851/500000)⟩⟩, ⟨.polynomial 37, [89, 70, 11, 79, 45], ⟨45, true, (222603/1000000)⟩⟩, ⟨.polynomial 38, [11, 68, 25, 69, 61], ⟨589, true, (120509/1000000)⟩⟩, ⟨.polynomial 8, [9, 74, 84, 77, 56], ⟨156, true, (26717/200000)⟩⟩, ⟨.polynomial 9, [11, 68, 84, 78, 54], ⟨139, true, (56151/250000)⟩⟩, ⟨.polynomial 46, [13, 91, 82, 96, 12, 36, 57], ⟨36, true, (14837/100000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (14837/100000)⟩, ⟨139, true, (56151/250000)⟩, ⟨156, true, (26717/200000)⟩, ⟨589, true, (120509/1000000)⟩, ⟨45, true, (222603/1000000)⟩, ⟨259, true, (101851/500000)⟩, ⟨245, true, (230881/1000000)⟩, ⟨138, true, (198997/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [84, 92, 75, 0, 83, 93, 50], ⟨46, true, (33153/250000)⟩⟩, ⟨.polynomial 14, [85, 20, 76, 19, 81, 89, 54], ⟨257, true, (211881/1000000)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 80, 88, 52], ⟨289, true, (159647/500000)⟩⟩, ⟨.polynomial 16, [96, 4, 94, 83, 32, 80, 70], ⟨569, true, (39211/250000)⟩⟩, ⟨.polynomial 47, [84, 92, 16, 86, 17, 78, 64], ⟨147, true, (160607/1000000)⟩⟩, ⟨.polynomial 43, [101, 1, 2, 98, 100, 15, 67], ⟨256, true, (8917/50000)⟩⟩, ⟨.polynomial 18, [100, 74, 22, 82, 36, 75, 56], ⟨78, true, (76559/500000)⟩⟩, ⟨.polynomial 44, [15, 75, 19, 83, 20, 76, 57], ⟨278, true, (140251/1000000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (140251/1000000)⟩, ⟨78, true, (76559/500000)⟩, ⟨256, true, (8917/50000)⟩, ⟨147, true, (160607/1000000)⟩, ⟨569, true, (39211/250000)⟩, ⟨289, true, (159647/500000)⟩, ⟨257, true, (211881/1000000)⟩, ⟨46, true, (33153/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨278, true, (140251/1000000)⟩, ⟨78, true, (76559/500000)⟩, ⟨256, true, (8917/50000)⟩, ⟨147, true, (160607/1000000)⟩, ⟨569, true, (39211/250000)⟩, ⟨257, true, (211881/1000000)⟩, ⟨46, true, (33153/250000)⟩, ⟨36, true, (14837/100000)⟩, ⟨156, true, (26717/200000)⟩, ⟨589, true, (120509/1000000)⟩, ⟨45, true, (222603/1000000)⟩, ⟨245, true, (230881/1000000)⟩, ⟨25, true, (43859/200000)⟩, ⟨568, true, (79361/200000)⟩, ⟨123, true, (178383/500000)⟩, ⟨234, true, (171727/500000)⟩, ⟨237, true, (78727/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 17, 18, 21, 22, 26, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [7, 59, 44], ⟨13, true, (33437/100000)⟩⟩, ⟨.polynomial 21, [61, 59, 5], ⟨59, true, (85711/250000)⟩⟩, ⟨.polynomial 24, [4, 56, 10], ⟨125, true, (16197/40000)⟩⟩, ⟨.polynomial 25, [8, 3, 39], ⟨258, true, (111283/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 48, 63, 11, 5, 47, 39], ⟨678, true, (20313/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [36, 23, 64, 11, 70, 20, 19], ⟨236, true, (171023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [34, 55, 61, 22, 18, 67, 16], ⟨57, true, (265317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [35, 56, 62, 23, 4, 54, 49], ⟨157, true, (230293/1000000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (230293/1000000)⟩, ⟨57, true, (265317/1000000)⟩, ⟨236, true, (171023/1000000)⟩, ⟨678, true, (20313/200000)⟩, ⟨258, true, (111283/250000)⟩, ⟨125, true, (16197/40000)⟩, ⟨59, true, (85711/250000)⟩, ⟨13, true, (33437/100000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 52, 62, 2, 19, 59, 50], ⟨456, true, (168273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [35, 53, 63, 3, 6, 56], ⟨156, true, (133697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [34, 48, 10, 65, 12, 1, 23], ⟨567, true, (202611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [32, 52, 57, 60, 25, 67, 8], ⟨127, true, (405333/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [31, 47, 50, 15, 27, 26, 69], ⟨237, true, (31529/200000)⟩⟩, ⟨.polynomial 28, [27, 35], ⟨239, true, (134713/500000)⟩⟩, ⟨.polynomial 30, [74, 73, 4], ⟨15, true, (319697/1000000)⟩⟩, ⟨.polynomial 31, [8, 16, 51], ⟨58, true, (102287/200000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (102287/200000)⟩, ⟨15, true, (319697/1000000)⟩, ⟨239, true, (134713/500000)⟩, ⟨237, true, (31529/200000)⟩, ⟨127, true, (405333/1000000)⟩, ⟨567, true, (202611/1000000)⟩, ⟨156, true, (133697/1000000)⟩, ⟨456, true, (168273/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [3, 71, 65], ⟨234, true, (68729/200000)⟩⟩, ⟨.polynomial 33, [11, 71, 61], ⟨123, true, (357023/1000000)⟩⟩, ⟨.polynomial 34, [20, 72, 8], ⟨125, true, (405037/1000000)⟩⟩, ⟨.polynomial 0, [11, 55, 54], ⟨158, true, (416293/1000000)⟩⟩, ⟨.polynomial 35, [9, 56, 15], ⟨568, true, (49647/125000)⟩⟩, ⟨.polynomial 1, [86, 19, 83, 82, 54], ⟨25, true, (219301/1000000)⟩⟩, ⟨.polynomial 2, [5, 69, 4, 73, 42], ⟨235, true, (2613/8000)⟩⟩, ⟨.polynomial 36, [5, 68, 80, 70, 50], ⟨138, true, (49773/250000)⟩⟩]
def state26 : List Endpoint := [⟨138, true, (49773/250000)⟩, ⟨235, true, (2613/8000)⟩, ⟨25, true, (219301/1000000)⟩, ⟨568, true, (49647/125000)⟩, ⟨158, true, (416293/1000000)⟩, ⟨125, true, (405037/1000000)⟩, ⟨123, true, (357023/1000000)⟩, ⟨234, true, (68729/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [7, 66, 80, 75, 44], ⟨245, true, (230911/1000000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 55], ⟨259, true, (204399/1000000)⟩⟩, ⟨.polynomial 37, [87, 68, 11, 77, 43], ⟨45, true, (55667/250000)⟩⟩, ⟨.polynomial 38, [11, 66, 25, 67, 59], ⟨589, true, (120561/1000000)⟩⟩, ⟨.polynomial 8, [9, 72, 82, 75, 54], ⟨156, true, (133713/1000000)⟩⟩, ⟨.polynomial 9, [11, 66, 82, 76, 52], ⟨139, true, (112317/500000)⟩⟩, ⟨.polynomial 46, [13, 89, 80, 94, 12, 36, 55], ⟨36, true, (148453/1000000)⟩⟩, ⟨.polynomial 13, [82, 90, 73, 0, 81, 91, 48], ⟨46, true, (132627/1000000)⟩⟩]
def state27 : List Endpoint := [⟨46, true, (132627/1000000)⟩, ⟨36, true, (148453/1000000)⟩, ⟨139, true, (112317/500000)⟩, ⟨156, true, (133713/1000000)⟩, ⟨589, true, (120561/1000000)⟩, ⟨45, true, (55667/250000)⟩, ⟨259, true, (204399/1000000)⟩, ⟨245, true, (230911/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [83, 20, 74, 19, 79, 87, 52], ⟨257, true, (663/3125)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 78, 86, 50], ⟨289, true, (63993/200000)⟩⟩, ⟨.polynomial 16, [94, 4, 92, 81, 32, 78, 68], ⟨569, true, (19607/125000)⟩⟩, ⟨.polynomial 47, [82, 90, 16, 84, 17, 76, 62], ⟨147, true, (160751/1000000)⟩⟩, ⟨.polynomial 43, [99, 1, 2, 96, 98, 15, 65], ⟨256, true, (178531/1000000)⟩⟩, ⟨.polynomial 18, [98, 72, 22, 80, 36, 73, 54], ⟨78, true, (153181/1000000)⟩⟩, ⟨.polynomial 44, [15, 73, 19, 81, 20, 74, 55], ⟨278, true, (70213/500000)⟩⟩, ⟨.polynomial 48, [8, 98, 83], ⟨13, true, (334453/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (334453/1000000)⟩, ⟨278, true, (70213/500000)⟩, ⟨78, true, (153181/1000000)⟩, ⟨256, true, (178531/1000000)⟩, ⟨147, true, (160751/1000000)⟩, ⟨569, true, (19607/125000)⟩, ⟨289, true, (63993/200000)⟩, ⟨257, true, (663/3125)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨13, true, (334453/1000000)⟩, ⟨278, true, (70213/500000)⟩, ⟨78, true, (153181/1000000)⟩, ⟨256, true, (178531/1000000)⟩, ⟨147, true, (160751/1000000)⟩, ⟨569, true, (19607/125000)⟩, ⟨257, true, (663/3125)⟩, ⟨46, true, (132627/1000000)⟩, ⟨36, true, (148453/1000000)⟩, ⟨156, true, (133713/1000000)⟩, ⟨589, true, (120561/1000000)⟩, ⟨45, true, (55667/250000)⟩, ⟨245, true, (230911/1000000)⟩, ⟨25, true, (219301/1000000)⟩, ⟨568, true, (49647/125000)⟩, ⟨123, true, (357023/1000000)⟩, ⟨234, true, (68729/200000)⟩, ⟨237, true, (31529/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [61, 59, 5], ⟨59, true, (42857/125000)⟩⟩, ⟨.polynomial 24, [4, 56, 10], ⟨125, true, (101311/250000)⟩⟩, ⟨.polynomial 25, [8, 3, 39], ⟨258, true, (222793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 48, 63, 11, 5, 47, 39], ⟨678, true, (50787/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [36, 23, 64, 11, 70, 20, 19], ⟨236, true, (85549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [34, 55, 61, 22, 18, 67, 16], ⟨57, true, (132669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [35, 56, 62, 23, 4, 54, 49], ⟨157, true, (230339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 52, 62, 2, 19, 59, 50], ⟨456, true, (168277/1000000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (168277/1000000)⟩, ⟨157, true, (230339/1000000)⟩, ⟨57, true, (132669/500000)⟩, ⟨236, true, (85549/500000)⟩, ⟨678, true, (50787/500000)⟩, ⟨258, true, (222793/500000)⟩, ⟨125, true, (101311/250000)⟩, ⟨59, true, (42857/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [35, 53, 63, 3, 6, 56], ⟨156, true, (133743/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [34, 48, 10, 65, 12, 1, 23], ⟨567, true, (101347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [32, 52, 57, 60, 25, 67, 8], ⟨127, true, (405551/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [31, 47, 50, 15, 27, 26, 69], ⟨237, true, (78851/500000)⟩⟩, ⟨.polynomial 28, [27, 35], ⟨239, true, (269621/1000000)⟩⟩, ⟨.polynomial 30, [74, 73, 4], ⟨15, true, (319743/1000000)⟩⟩, ⟨.polynomial 31, [8, 16, 51], ⟨58, true, (511519/1000000)⟩⟩, ⟨.polynomial 32, [3, 71, 65], ⟨234, true, (171851/500000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (171851/500000)⟩, ⟨58, true, (511519/1000000)⟩, ⟨15, true, (319743/1000000)⟩, ⟨239, true, (269621/1000000)⟩, ⟨237, true, (78851/500000)⟩, ⟨127, true, (405551/1000000)⟩, ⟨567, true, (101347/500000)⟩, ⟨156, true, (133743/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [11, 71, 61], ⟨123, true, (178549/500000)⟩⟩, ⟨.polynomial 34, [20, 72, 8], ⟨125, true, (202637/500000)⟩⟩, ⟨.polynomial 0, [11, 55, 54], ⟨158, true, (416339/1000000)⟩⟩, ⟨.polynomial 35, [9, 56, 15], ⟨568, true, (99317/250000)⟩⟩, ⟨.polynomial 1, [86, 19, 83, 82, 54], ⟨25, true, (109651/500000)⟩⟩, ⟨.polynomial 2, [5, 69, 4, 73, 42], ⟨235, true, (81671/250000)⟩⟩, ⟨.polynomial 36, [5, 68, 80, 70, 50], ⟨138, true, (2489/12500)⟩⟩, ⟨.polynomial 4, [7, 66, 80, 75, 44], ⟨245, true, (230919/1000000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (230919/1000000)⟩, ⟨138, true, (2489/12500)⟩, ⟨235, true, (81671/250000)⟩, ⟨25, true, (109651/500000)⟩, ⟨568, true, (99317/250000)⟩, ⟨158, true, (416339/1000000)⟩, ⟨125, true, (202637/500000)⟩, ⟨123, true, (178549/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [3, 34, 23, 21, 55], ⟨259, true, (51149/250000)⟩⟩, ⟨.polynomial 37, [87, 68, 11, 77, 43], ⟨45, true, (111343/500000)⟩⟩, ⟨.polynomial 38, [11, 66, 25, 67, 59], ⟨589, true, (60287/500000)⟩⟩, ⟨.polynomial 8, [9, 72, 82, 75, 54], ⟨156, true, (133747/1000000)⟩⟩, ⟨.polynomial 9, [11, 66, 82, 76, 52], ⟨139, true, (224643/1000000)⟩⟩, ⟨.polynomial 46, [13, 89, 80, 94, 12, 36, 55], ⟨36, true, (148477/1000000)⟩⟩, ⟨.polynomial 13, [82, 90, 73, 0, 81, 91, 48], ⟨46, true, (16579/125000)⟩⟩, ⟨.polynomial 14, [83, 20, 74, 19, 79, 87, 52], ⟨257, true, (212239/1000000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (212239/1000000)⟩, ⟨46, true, (16579/125000)⟩, ⟨36, true, (148477/1000000)⟩, ⟨139, true, (224643/1000000)⟩, ⟨156, true, (133747/1000000)⟩, ⟨589, true, (60287/500000)⟩, ⟨45, true, (111343/500000)⟩, ⟨259, true, (51149/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [13, 19, 9, 7, 78, 86, 50], ⟨289, true, (320157/1000000)⟩⟩, ⟨.polynomial 16, [94, 4, 92, 81, 32, 78, 68], ⟨569, true, (156859/1000000)⟩⟩, ⟨.polynomial 47, [82, 90, 16, 84, 17, 76, 62], ⟨147, true, (16079/100000)⟩⟩, ⟨.polynomial 43, [99, 1, 2, 96, 98, 15, 65], ⟨256, true, (178581/1000000)⟩⟩, ⟨.polynomial 18, [98, 72, 22, 80, 36, 73, 54], ⟨78, true, (153197/1000000)⟩⟩, ⟨.polynomial 44, [15, 73, 19, 81, 20, 74, 55], ⟨278, true, (70237/500000)⟩⟩, ⟨.polynomial 48, [8, 98, 83], ⟨13, true, (334477/1000000)⟩⟩, ⟨.polynomial 21, [100, 98, 5], ⟨59, true, (342859/1000000)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (342859/1000000)⟩, ⟨13, true, (334477/1000000)⟩, ⟨278, true, (70237/500000)⟩, ⟨78, true, (153197/1000000)⟩, ⟨256, true, (178581/1000000)⟩, ⟨147, true, (16079/100000)⟩, ⟨569, true, (156859/1000000)⟩, ⟨289, true, (320157/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨59, true, (342859/1000000)⟩, ⟨13, true, (334477/1000000)⟩, ⟨278, true, (70237/500000)⟩, ⟨78, true, (153197/1000000)⟩, ⟨256, true, (178581/1000000)⟩, ⟨147, true, (16079/100000)⟩, ⟨257, true, (212239/1000000)⟩, ⟨46, true, (16579/125000)⟩, ⟨36, true, (148477/1000000)⟩, ⟨156, true, (133747/1000000)⟩, ⟨589, true, (60287/500000)⟩, ⟨45, true, (111343/500000)⟩, ⟨245, true, (230919/1000000)⟩, ⟨25, true, (109651/500000)⟩, ⟨568, true, (99317/250000)⟩, ⟨123, true, (178549/500000)⟩, ⟨234, true, (171851/500000)⟩, ⟨237, true, (78851/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨345, false, (233251/500000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨125, false, (405211802501/500000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨45, false, (329491953389/500000000000)⟩, ⟨39, false, (2060295587/2500000000)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (110445365617/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 16, 19, 20, 23, 24, 28, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [4, 55, 9], ⟨125, true, (25333/62500)⟩⟩, ⟨.polynomial 25, [7, 3, 38], ⟨258, true, (445713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [37, 47, 62, 10, 5, 46, 38], ⟨678, true, (12697/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [35, 22, 63, 10, 69, 19, 18], ⟨236, true, (2139/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [33, 54, 60, 21, 17, 66, 15], ⟨57, true, (265343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [34, 55, 61, 22, 4, 53, 48], ⟨157, true, (230351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [33, 51, 61, 2, 18, 58, 49], ⟨456, true, (84139/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [34, 52, 62, 3, 6, 55], ⟨156, true, (26751/200000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (26751/200000)⟩, ⟨456, true, (84139/500000)⟩, ⟨157, true, (230351/1000000)⟩, ⟨57, true, (265343/1000000)⟩, ⟨236, true, (2139/12500)⟩, ⟨678, true, (12697/125000)⟩, ⟨258, true, (445713/1000000)⟩, ⟨125, true, (25333/62500)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [33, 47, 10, 64, 12, 1, 22], ⟨567, true, (50679/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [31, 51, 56, 59, 24, 66, 8], ⟨127, true, (405613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [30, 46, 49, 15, 26, 25, 68], ⟨237, true, (78859/500000)⟩⟩, ⟨.polynomial 28, [26, 34], ⟨239, true, (269677/1000000)⟩⟩, ⟨.polynomial 30, [73, 72, 4], ⟨15, true, (63951/200000)⟩⟩, ⟨.polynomial 31, [8, 16, 50], ⟨58, true, (25577/50000)⟩⟩, ⟨.polynomial 32, [3, 70, 64], ⟨234, true, (171859/500000)⟩⟩, ⟨.polynomial 33, [11, 70, 60], ⟨123, true, (1116/3125)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (1116/3125)⟩, ⟨234, true, (171859/500000)⟩, ⟨58, true, (25577/50000)⟩, ⟨15, true, (63951/200000)⟩, ⟨239, true, (269677/1000000)⟩, ⟨237, true, (78859/500000)⟩, ⟨127, true, (405613/1000000)⟩, ⟨567, true, (50679/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [20, 71, 8], ⟨125, true, (50667/125000)⟩⟩, ⟨.polynomial 0, [11, 54, 53], ⟨158, true, (416351/1000000)⟩⟩, ⟨.polynomial 35, [9, 55, 15], ⟨568, true, (99323/250000)⟩⟩, ⟨.polynomial 1, [85, 19, 82, 81, 53], ⟨25, true, (219303/1000000)⟩⟩, ⟨.polynomial 2, [5, 68, 4, 72, 41], ⟨235, true, (326701/1000000)⟩⟩, ⟨.polynomial 36, [5, 67, 79, 69, 49], ⟨138, true, (199129/1000000)⟩⟩, ⟨.polynomial 4, [7, 65, 79, 74, 43], ⟨245, true, (115461/500000)⟩⟩, ⟨.polynomial 45, [3, 33, 23, 21, 54], ⟨259, true, (204651/1000000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (204651/1000000)⟩, ⟨245, true, (115461/500000)⟩, ⟨138, true, (199129/1000000)⟩, ⟨235, true, (326701/1000000)⟩, ⟨25, true, (219303/1000000)⟩, ⟨568, true, (99323/250000)⟩, ⟨158, true, (416351/1000000)⟩, ⟨125, true, (50667/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [10, 64, 24, 65, 57], ⟨589, true, (60289/500000)⟩⟩, ⟨.polynomial 8, [8, 70, 80, 73, 52], ⟨156, true, (33439/250000)⟩⟩, ⟨.polynomial 9, [10, 64, 80, 74, 50], ⟨139, true, (44929/200000)⟩⟩, ⟨.polynomial 46, [12, 87, 78, 92, 11, 34, 53], ⟨36, true, (37121/250000)⟩⟩, ⟨.polynomial 13, [80, 88, 71, 0, 79, 89, 46], ⟨46, true, (132633/1000000)⟩⟩, ⟨.polynomial 14, [81, 19, 72, 18, 77, 85, 50], ⟨257, true, (212261/1000000)⟩⟩, ⟨.polynomial 41, [12, 18, 8, 6, 76, 84, 48], ⟨289, true, (80053/250000)⟩⟩, ⟨.polynomial 16, [92, 4, 90, 79, 31, 76, 66], ⟨569, true, (7843/50000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (7843/50000)⟩, ⟨289, true, (80053/250000)⟩, ⟨257, true, (212261/1000000)⟩, ⟨46, true, (132633/1000000)⟩, ⟨36, true, (37121/250000)⟩, ⟨139, true, (44929/200000)⟩, ⟨156, true, (33439/250000)⟩, ⟨589, true, (60289/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨569, true, (7843/50000)⟩, ⟨289, true, (80053/250000)⟩, ⟨257, true, (212261/1000000)⟩, ⟨46, true, (132633/1000000)⟩, ⟨36, true, (37121/250000)⟩, ⟨156, true, (33439/250000)⟩, ⟨589, true, (60289/500000)⟩, ⟨245, true, (115461/500000)⟩, ⟨235, true, (326701/1000000)⟩, ⟨25, true, (219303/1000000)⟩, ⟨568, true, (99323/250000)⟩, ⟨125, true, (50667/125000)⟩, ⟨123, true, (1116/3125)⟩, ⟨234, true, (171859/500000)⟩, ⟨15, true, (63951/200000)⟩, ⟨237, true, (78859/500000)⟩, ⟨13, true, (334477/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨129, false, (470274328919/1000000000000)⟩, ⟨248, false, (12924217197/20000000000)⟩, ⟨124, false, (17396457707/20000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨234, false, (646239480123/1000000000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨58, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨13, false, (637467789/976562500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 15, 16, 17, 19, 21, 33, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [58, 35, 54, 49, 9, 43, 25], ⟨47, true, (52473/500000)⟩⟩, ⟨.polynomial 47, [42, 50, 12, 44, 13, 36, 26], ⟨147, true, (201/1250)⟩⟩, ⟨.polynomial 43, [58, 2, 3, 55, 57, 12, 29], ⟨256, true, (35719/200000)⟩⟩, ⟨.polynomial 18, [57, 34, 17, 40, 19, 35, 20], ⟨78, true, (76601/500000)⟩⟩, ⟨.polynomial 44, [12, 35, 15, 41, 16, 36, 21], ⟨278, true, (140487/1000000)⟩⟩, ⟨.polynomial 21, [58, 56, 5], ⟨59, true, (17143/50000)⟩⟩, ⟨.polynomial 24, [3, 54, 11], ⟨125, true, (405351/1000000)⟩⟩, ⟨.polynomial 25, [9, 2, 39], ⟨258, true, (111437/250000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (111437/250000)⟩, ⟨125, true, (405351/1000000)⟩, ⟨59, true, (17143/50000)⟩, ⟨278, true, (140487/1000000)⟩, ⟨78, true, (76601/500000)⟩, ⟨256, true, (35719/200000)⟩, ⟨147, true, (201/1250)⟩, ⟨47, true, (52473/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 46, 60, 12, 4, 45, 39], ⟨678, true, (101577/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 27, 61, 12, 67, 22, 21], ⟨236, true, (171127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [36, 53, 59, 25, 3, 51, 46], ⟨157, true, (115177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [35, 49, 59, 1, 18, 56, 47], ⟨456, true, (168279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [36, 50, 60, 2, 5, 53], ⟨156, true, (66879/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [35, 47, 8, 62, 10, 1, 23], ⟨567, true, (101361/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 45, 48, 12, 27, 26, 64], ⟨237, true, (157723/1000000)⟩⟩, ⟨.polynomial 28, [27, 36], ⟨239, true, (134847/500000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (134847/500000)⟩, ⟨237, true, (157723/1000000)⟩, ⟨567, true, (101361/500000)⟩, ⟨156, true, (66879/500000)⟩, ⟨456, true, (168279/1000000)⟩, ⟨157, true, (115177/500000)⟩, ⟨236, true, (171127/1000000)⟩, ⟨678, true, (101577/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [1, 65, 59], ⟨234, true, (343723/1000000)⟩⟩, ⟨.polynomial 33, [7, 65, 55], ⟨123, true, (357127/1000000)⟩⟩, ⟨.polynomial 34, [15, 66, 5], ⟨125, true, (405353/1000000)⟩⟩, ⟨.polynomial 0, [8, 51, 50], ⟨158, true, (208177/500000)⟩⟩, ⟨.polynomial 35, [6, 52, 11], ⟨568, true, (397299/1000000)⟩⟩, ⟨.polynomial 36, [3, 60, 71, 62, 46], ⟨138, true, (199131/1000000)⟩⟩, ⟨.polynomial 45, [31, 28, 16, 14, 50], ⟨259, true, (102333/500000)⟩⟩, ⟨.polynomial 46, [6, 75, 67, 80, 5, 26, 46], ⟨36, true, (74243/500000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (74243/500000)⟩, ⟨259, true, (102333/500000)⟩, ⟨138, true, (199131/1000000)⟩, ⟨568, true, (397299/1000000)⟩, ⟨158, true, (208177/500000)⟩, ⟨125, true, (405353/1000000)⟩, ⟨123, true, (357127/1000000)⟩, ⟨234, true, (343723/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨36, true, (74243/500000)⟩, ⟨259, true, (102333/500000)⟩, ⟨138, true, (199131/1000000)⟩, ⟨568, true, (397299/1000000)⟩, ⟨158, true, (208177/500000)⟩, ⟨125, true, (405353/1000000)⟩, ⟨123, true, (357127/1000000)⟩, ⟨234, true, (343723/1000000)⟩, ⟨239, true, (134847/500000)⟩, ⟨156, true, (66879/500000)⟩, ⟨59, true, (17143/50000)⟩, ⟨47, true, (52473/500000)⟩, ⟨569, true, (7843/50000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (155003/1000000)⟩, ⟨148, false, (369879531387/500000000000)⟩, ⟨134, false, (216565591603/250000000000)⟩, ⟨123, false, (652764827361/1000000000000)⟩, ⟨235, false, (749523/1000000)⟩, ⟨89, false, (35037/40000)⟩, ⟨14, false, (46677/62500)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (33434408397/250000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (266749/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4185485389/7812500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (266749/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (4032045423/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 18, 23, 24, 41, 42, 43, 44, 48, 49, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [35, 41, 26, 0, 34, 42, 13], ⟨46, true, (66317/500000)⟩⟩, ⟨.polynomial 41, [5, 9, 3, 2, 30, 38, 14], ⟨289, true, (80057/250000)⟩⟩, ⟨.polynomial 47, [33, 41, 7, 35, 8, 27, 20], ⟨147, true, (160803/1000000)⟩⟩, ⟨.polynomial 43, [48, 15, 1, 45, 47, 6, 22], ⟨256, true, (89299/500000)⟩⟩, ⟨.polynomial 48, [4, 45, 32], ⟨13, true, (167243/500000)⟩⟩, ⟨.polynomial 24, [1, 43, 14], ⟨125, true, (101339/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [26, 20, 47, 5, 52, 13, 12], ⟨236, true, (171129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [24, 35, 45, 0, 1, 38], ⟨156, true, (133759/1000000)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (133759/1000000)⟩, ⟨236, true, (171129/1000000)⟩, ⟨125, true, (101339/250000)⟩, ⟨13, true, (167243/500000)⟩, ⟨256, true, (89299/500000)⟩, ⟨147, true, (160803/1000000)⟩, ⟨289, true, (80057/250000)⟩, ⟨46, true, (66317/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [23, 29, 32, 5, 15, 14, 48], ⟨237, true, (6309/40000)⟩⟩, ⟨.polynomial 30, [51, 50, 1], ⟨15, true, (319759/1000000)⟩⟩, ⟨.polynomial 32, [1, 49, 43], ⟨234, true, (13749/40000)⟩⟩, ⟨.polynomial 33, [4, 49, 39], ⟨123, true, (357129/1000000)⟩⟩, ⟨.polynomial 34, [8, 50, 4], ⟨125, true, (405357/1000000)⟩⟩, ⟨.polynomial 2, [2, 44, 1, 48, 29], ⟨235, true, (81677/250000)⟩⟩, ⟨.polynomial 18, [57, 35, 4, 41, 9, 36, 27], ⟨78, true, (38301/250000)⟩⟩, ⟨.polynomial 44, [1, 36, 2, 42, 3, 37, 28], ⟨278, true, (35123/250000)⟩⟩]
def state42 : List Endpoint := [⟨278, true, (35123/250000)⟩, ⟨78, true, (38301/250000)⟩, ⟨235, true, (81677/250000)⟩, ⟨125, true, (405357/1000000)⟩, ⟨123, true, (357129/1000000)⟩, ⟨234, true, (13749/40000)⟩, ⟨15, true, (319759/1000000)⟩, ⟨237, true, (6309/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨278, true, (35123/250000)⟩, ⟨78, true, (38301/250000)⟩, ⟨123, true, (357129/1000000)⟩, ⟨59, true, (17143/50000)⟩, ⟨47, true, (52473/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 4, 26, 27, 29, 39, 40, 44, 45, 46, 48, 52, 53, 55, 57, 58] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 49, [4, 1, 7], ⟨48, true, (7023/20000)⟩⟩, ⟨.polynomial 50, [15, 1, 8], ⟨248, true, (81623/250000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (81623/250000)⟩, ⟨48, true, (7023/20000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-7023/20000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-17143/50000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-357129/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-81623/250000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-38301/250000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (7023/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((7023/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (17143/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((17143/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (357129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((357129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (81623/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((81623/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (38301/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((38301/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31033/250000),(226329/500000)), ((62303/500000),(460219/1000000)), ((133707/250000),(873791/1000000)), ((66351/125000),(430421/500000)), ((106807/200000),(430421/500000)), ((571141/1000000),(870481/1000000)), ((31151/250000),(186611/500000)), ((89733/250000),(639917/1000000)), ((627327/1000000),(873791/1000000)), ((138661/500000),(630621/1000000)), ((2542/3125),1), ((31033/250000),(488027/1000000)), ((71401/500000),(234771/500000)), ((150049/200000),1)]

def box0 : Box := [((4963/40000),(90733/200000)), ((4981/40000),(92223/200000)), ((53459/100000),(437003/500000)), ((265357/500000),(862201/1000000)), ((266749/500000),(430631/500000)), ((114127/200000),(870907/1000000)), ((62261/500000),(374907/1000000)), ((179213/500000),(40027/62500)), ((626421/1000000),(13657/15625)), ((238217/1000000),(158033/250000)), ((162611/200000),1), ((4963/40000),(48927/100000)), ((14197/100000),(18831/40000)), ((749023/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(511051/1000000)⟩, ⟨1,12,false,(18831/40000)⟩, ⟨2,2,true,(53459/100000)⟩, ⟨3,11,false,(48927/100000)⟩, ⟨4,12,true,(14197/100000)⟩, ⟨5,2,false,(437003/500000)⟩, ⟨6,10,true,(162611/200000)⟩, ⟨7,4,false,(430631/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4963/40000),(453143/1000000)), ((4981/40000),(92223/200000)), ((53459/100000),(437003/500000)), ((265357/500000),(862201/1000000)), ((266749/500000),(430631/500000)), ((114127/200000),(870707/1000000)), ((124559/1000000),(374907/1000000)), ((71747/200000),(160053/250000)), ((626421/1000000),(437003/500000)), ((277279/1000000),(158033/250000)), ((162611/200000),1), ((4963/40000),(48927/100000)), ((14197/100000),(18831/40000)), ((46837/62500),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(870707/1000000)⟩, ⟨8,13,true,(46837/62500)⟩, ⟨9,6,true,(124559/1000000)⟩, ⟨10,7,false,(160053/250000)⟩, ⟨11,8,false,(437003/500000)⟩, ⟨12,9,true,(277279/1000000)⟩, ⟨13,0,false,(453143/1000000)⟩, ⟨13,7,true,(71747/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24817/200000),(453143/1000000)), ((124561/1000000),(92223/200000)), ((53459/100000),(437003/500000)), ((265357/500000),(430631/500000)), ((266749/500000),(430631/500000)), ((8921/15625),(870707/1000000)), ((124559/1000000),(3743/10000)), ((71747/200000),(160053/250000)), ((626899/1000000),(437003/500000)), ((277279/1000000),(63189/100000)), ((162611/200000),1), ((24817/200000),(48927/100000)), ((14197/100000),(18831/40000)), ((46837/62500),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(63189/100000)⟩, ⟨15,6,false,(3743/10000)⟩, ⟨16,8,true,(626899/1000000)⟩, ⟨17,0,true,(24817/200000)⟩, ⟨18,11,true,(24817/200000)⟩, ⟨19,1,true,(124561/1000000)⟩, ⟨20,5,true,(8921/15625)⟩, ⟨21,3,false,(430631/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24817/200000),(453143/1000000)), ((124561/1000000),(11513/25000)), ((1671/3125),(218461/250000)), ((530743/1000000),(430631/500000)), ((266781/500000),(430631/500000)), ((8921/15625),(870707/1000000)), ((124559/1000000),(3743/10000)), ((71747/200000),(160053/250000)), ((626899/1000000),(437003/500000)), ((277279/1000000),(63189/100000)), ((162611/200000),1), ((24817/200000),(122079/250000)), ((14259/100000),(58729/125000)), ((46837/62500),1)]
def cutGroup3 : List Cut := [⟨22,4,true,(266781/500000)⟩, ⟨23,1,false,(11513/25000)⟩, ⟨23,3,true,(530743/1000000)⟩, ⟨1,12,false,(58729/125000)⟩, ⟨2,2,true,(1671/3125)⟩, ⟨3,11,false,(122079/250000)⟩, ⟨4,12,true,(14259/100000)⟩, ⟨5,2,false,(218461/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24817/200000),(453143/1000000)), ((124561/1000000),(11513/25000)), ((1671/3125),(218461/250000)), ((530743/1000000),(430631/500000)), ((266781/500000),(860987/1000000)), ((8921/15625),(435273/500000)), ((124587/1000000),(3743/10000)), ((71747/200000),(640003/1000000)), ((626899/1000000),(218461/250000)), ((277289/1000000),(63189/100000)), ((406577/500000),1), ((24817/200000),(122079/250000)), ((14259/100000),(58729/125000)), ((11719/15625),1)]
def cutGroup4 : List Cut := [⟨6,10,true,(406577/500000)⟩, ⟨7,4,false,(860987/1000000)⟩, ⟨8,5,false,(435273/500000)⟩, ⟨8,13,true,(11719/15625)⟩, ⟨9,6,true,(124587/1000000)⟩, ⟨10,7,false,(640003/1000000)⟩, ⟨11,8,false,(218461/250000)⟩, ⟨12,9,true,(277289/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62059/500000),(56601/125000)), ((124593/1000000),(11513/25000)), ((1671/3125),(218461/250000)), ((530743/1000000),(430631/500000)), ((266781/500000),(860987/1000000)), ((8921/15625),(435273/500000)), ((124587/1000000),(9337/25000)), ((358847/1000000),(640003/1000000)), ((626989/1000000),(218461/250000)), ((277289/1000000),(630917/1000000)), ((406577/500000),1), ((62059/500000),(122079/250000)), ((14259/100000),(58729/125000)), ((11719/15625),1)]
def cutGroup5 : List Cut := [⟨13,0,false,(56601/125000)⟩, ⟨13,7,true,(358847/1000000)⟩, ⟨14,9,false,(630917/1000000)⟩, ⟨15,6,false,(9337/25000)⟩, ⟨16,8,true,(626989/1000000)⟩, ⟨17,0,true,(62059/500000)⟩, ⟨18,11,true,(62059/500000)⟩, ⟨19,1,true,(124593/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62059/500000),(56601/125000)), ((124593/1000000),(2877/6250)), ((133707/250000),(218461/250000)), ((530791/1000000),(860987/1000000)), ((106807/200000),(860987/1000000)), ((35691/62500),(435273/500000)), ((124587/1000000),(9337/25000)), ((358847/1000000),(640003/1000000)), ((626989/1000000),(218461/250000)), ((277289/1000000),(630917/1000000)), ((406577/500000),1), ((62059/500000),(122079/250000)), ((14259/100000),(234771/500000)), ((11719/15625),1)]
def cutGroup6 : List Cut := [⟨20,5,true,(35691/62500)⟩, ⟨21,3,false,(860987/1000000)⟩, ⟨22,4,true,(5337/10000)⟩, ⟨23,1,false,(2877/6250)⟩, ⟨23,3,true,(530791/1000000)⟩, ⟨1,4,true,(106807/200000)⟩, ⟨1,12,false,(234771/500000)⟩, ⟨2,2,true,(133707/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62059/500000),(56601/125000)), ((124593/1000000),(2877/6250)), ((133707/250000),(873791/1000000)), ((530791/1000000),(860987/1000000)), ((106807/200000),(430421/500000)), ((35691/62500),(870481/1000000)), ((31151/250000),(9337/25000)), ((358847/1000000),(640003/1000000)), ((626989/1000000),(218461/250000)), ((277289/1000000),(630917/1000000)), ((2542/3125),1), ((62059/500000),(488027/1000000)), ((71401/500000),(234771/500000)), ((150049/200000),1)]
def cutGroup7 : List Cut := [⟨3,11,false,(488027/1000000)⟩, ⟨4,12,true,(71401/500000)⟩, ⟨5,2,false,(873791/1000000)⟩, ⟨6,10,true,(2542/3125)⟩, ⟨7,4,false,(430421/500000)⟩, ⟨8,5,false,(870481/1000000)⟩, ⟨8,13,true,(150049/200000)⟩, ⟨9,6,true,(31151/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62059/500000),(226329/500000)), ((124593/1000000),(2877/6250)), ((133707/250000),(873791/1000000)), ((530791/1000000),(860987/1000000)), ((106807/200000),(430421/500000)), ((35691/62500),(870481/1000000)), ((31151/250000),(186611/500000)), ((89733/250000),(639917/1000000)), ((627327/1000000),(873791/1000000)), ((138661/500000),(630621/1000000)), ((2542/3125),1), ((62059/500000),(488027/1000000)), ((71401/500000),(234771/500000)), ((150049/200000),1)]
def cutGroup8 : List Cut := [⟨10,7,false,(639917/1000000)⟩, ⟨11,8,false,(873791/1000000)⟩, ⟨12,9,true,(138661/500000)⟩, ⟨13,0,false,(226329/500000)⟩, ⟨13,7,true,(89733/250000)⟩, ⟨14,9,false,(630621/1000000)⟩, ⟨15,6,false,(186611/500000)⟩, ⟨16,8,true,(627327/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,0,true,(31033/250000)⟩, ⟨18,11,true,(31033/250000)⟩, ⟨19,1,true,(62303/500000)⟩, ⟨20,5,true,(571141/1000000)⟩, ⟨21,3,false,(430421/500000)⟩, ⟨23,1,false,(460219/1000000)⟩, ⟨23,3,true,(66351/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state43, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  exact coordinate_bounds p hbox hs hstate43


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13075756639/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-56724320549/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-103123257003/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-12523478067/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((85533276883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-111535541873/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-7869577791/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-119492661877/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-161098545819/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10187631119/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((57864579641/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-22867613083/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((17569702049/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (2307838287/3125000000)⟩, ⟨135, false, (866395295191/1000000000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨59, false, (3930676617/6250000000)⟩, ⟨58, false, (218967/250000)⟩, ⟨15, false, (321244282929/500000000000)⟩, ⟨48, false, (73671/100000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨29, false, (232219565267/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (209344400813/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨349, true, (309266274397/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (358447688489/1000000000000)⟩, ⟨249, true, (179912287709/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (12247504317/62500000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (2307838287/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((2307838287/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (866395295191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((866395295191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (216331448227/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((216331448227/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (232927323853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232927323853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (468334494363/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((468334494363/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (808953709663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((808953709663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (32245575687/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((32245575687/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (434639961383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((434639961383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (130430261597/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((130430261597/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149837/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149837/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (64492991377/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((64492991377/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (218967/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((218967/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (3930676617/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((3930676617/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218967/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218967/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (321244282929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((321244282929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (73671/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((73671/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (746349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((746349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (32934439117/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((32934439117/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (205902690783/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((205902690783/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (652153039059/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((652153039059/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (232219565267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((232219565267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (209344400813/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-209344400813/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (26933312673/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-26933312673/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (534137708567/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-534137708567/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (309266274397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-309266274397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (535898387597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-535898387597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (358447688489/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-358447688489/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (179912287709/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-179912287709/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (552578987073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-552578987073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (12247504317/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12247504317/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267234521103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267234521103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (39442943/390625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-39442943/390625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(-1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (120409/62500)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (-1,[289, 56]), (1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 3 5 1
def clause : Clause := [[(-1,[235, 178]), (1,[135, 278]), (-1,[125, 378]), (-1,[123, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,2,8,9⟩
def clause : Clause := [[(-1,[25, 589]), (1,[58, 259]), (-1,[59, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(1,[235, 147]), (-1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (139/250) (38/125) (120409/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (139/250) (309266274397/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (309266274397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-309266274397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 23, 21], ⟨158, true, (24709/62500)⟩⟩, ⟨.polynomial 1, [65, 56, 62, 61, 19], ⟨25, true, (53139/250000)⟩⟩, ⟨.polynomial 2, [53, 37, 52, 42, 4], ⟨235, true, (262173/1000000)⟩⟩, ⟨.polynomial 3, [54, 37, 0, 41, 6], ⟨237, true, (27009/250000)⟩⟩, ⟨.polynomial 4, [55, 34, 52, 44, 6], ⟨245, true, (221583/1000000)⟩⟩, ⟨.polynomial 5, [53, 43, 52, 44, 15], ⟨147, true, (981/6250)⟩⟩, ⟨.polynomial 6, [66, 33, 61, 46, 23], ⟨359, true, (193637/1000000)⟩⟩, ⟨.polynomial 7, [55, 39, 51, 46, 15], ⟨146, true, (77611/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (77611/500000)⟩, ⟨359, true, (193637/1000000)⟩, ⟨147, true, (981/6250)⟩, ⟨245, true, (221583/1000000)⟩, ⟨237, true, (27009/250000)⟩, ⟨235, true, (262173/1000000)⟩, ⟨25, true, (53139/250000)⟩, ⟨158, true, (24709/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 40, 52, 43, 16], ⟨156, true, (127287/1000000)⟩⟩, ⟨.polynomial 9, [59, 33, 51, 44, 14], ⟨139, true, (216293/1000000)⟩⟩, ⟨.polynomial 10, [60, 66, 42, 8, 54, 70, 24], ⟨236, true, (37129/250000)⟩⟩, ⟨.polynomial 11, [43, 66, 33, 71, 1, 67, 25], ⟨369, true, (149057/1000000)⟩⟩, ⟨.polynomial 12, [9, 66, 47, 75, 62, 68, 17], ⟨36, true, (123621/1000000)⟩⟩, ⟨.polynomial 13, [53, 67, 43, 0, 52, 69, 14], ⟨46, true, (106687/1000000)⟩⟩, ⟨.polynomial 14, [54, 57, 44, 10, 49, 61, 16], ⟨257, true, (82087/500000)⟩⟩, ⟨.polynomial 15, [13, 47, 71, 65, 78, 50, 34], ⟨256, true, (36567/250000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (36567/250000)⟩, ⟨257, true, (82087/500000)⟩, ⟨46, true, (106687/1000000)⟩, ⟨36, true, (123621/1000000)⟩, ⟨369, true, (149057/1000000)⟩, ⟨236, true, (37129/250000)⟩, ⟨139, true, (216293/1000000)⟩, ⟨156, true, (127287/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 6, 68, 51, 71, 48, 35], ⟨569, true, (146801/1000000)⟩⟩, ⟨.polynomial 17, [81, 46, 77, 64, 15, 55, 26], ⟨47, true, (26069/250000)⟩⟩, ⟨.polynomial 18, [78, 39, 75, 49, 77, 41, 19], ⟨78, true, (117267/1000000)⟩⟩, ⟨.polynomial 19, [70, 40, 67, 50, 69, 45, 21], ⟨278, true, (59679/500000)⟩⟩, ⟨.polynomial 20, [7, 72, 8], ⟨39, true, (182839/500000)⟩⟩, ⟨.polynomial 21, [77, 73, 4], ⟨59, true, (332801/1000000)⟩⟩, ⟨.polynomial 22, [18, 69, 60], ⟨234, true, (73509/250000)⟩⟩, ⟨.polynomial 23, [12, 67, 55], ⟨123, true, (83629/250000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (83629/250000)⟩, ⟨234, true, (73509/250000)⟩, ⟨59, true, (332801/1000000)⟩, ⟨39, true, (182839/500000)⟩, ⟨278, true, (59679/500000)⟩, ⟨78, true, (117267/1000000)⟩, ⟨47, true, (26069/250000)⟩, ⟨569, true, (146801/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 68, 15], ⟨125, true, (73311/200000)⟩⟩, ⟨.polynomial 25, [10, 5, 48], ⟨258, true, (94133/250000)⟩⟩, ⟨.polynomial 26, [4, 46], ⟨259, true, (18171/100000)⟩⟩, ⟨.polynomial 27, [67], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [48, 69, 80, 91, 88, 25, 21], ⟨356, true, (275609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [45, 21, 83, 15, 93, 6, 5], ⟨236, true, (152573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [45, 56, 11, 12, 94, 7, 79], ⟨237, true, (1/8)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [43, 14, 83, 87, 91, 10], ⟨36, true, (133109/1000000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (133109/1000000)⟩, ⟨237, true, (1/8)⟩, ⟨236, true, (152573/1000000)⟩, ⟨356, true, (275609/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (18171/100000)⟩, ⟨258, true, (94133/250000)⟩, ⟨125, true, (73311/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [42, 70, 79, 1, 30, 92, 90], ⟨57, true, (123583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [43, 71, 80, 2, 8, 68, 63], ⟨157, true, (225709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [42, 66, 78, 4, 29, 74, 64], ⟨456, true, (167643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [43, 67, 79, 5, 10, 70], ⟨156, true, (128443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [44, 68, 80, 6, 10, 69, 35], ⟨568, true, (320127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [45, 69, 81, 7, 17, 68, 58], ⟨678, true, (48379/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [44, 64, 18, 85, 22, 3, 1], ⟨567, true, (35059/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 61, 80, 83, 16, 78, 75], ⟨346, true, (5392/15625)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (5392/15625)⟩, ⟨567, true, (35059/200000)⟩, ⟨678, true, (48379/500000)⟩, ⟨568, true, (320127/1000000)⟩, ⟨156, true, (128443/1000000)⟩, ⟨456, true, (167643/1000000)⟩, ⟨157, true, (225709/1000000)⟩, ⟨57, true, (123583/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (5392/15625)⟩, ⟨567, true, (35059/200000)⟩, ⟨678, true, (48379/500000)⟩, ⟨156, true, (128443/1000000)⟩, ⟨157, true, (225709/1000000)⟩, ⟨57, true, (123583/500000)⟩, ⟨36, true, (133109/1000000)⟩, ⟨236, true, (152573/1000000)⟩, ⟨356, true, (275609/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (18171/100000)⟩, ⟨125, true, (73311/200000)⟩, ⟨123, true, (83629/250000)⟩, ⟨234, true, (73509/250000)⟩, ⟨59, true, (332801/1000000)⟩, ⟨78, true, (117267/1000000)⟩, ⟨256, true, (36567/250000)⟩, ⟨146, true, (77611/500000)⟩, ⟨147, true, (981/6250)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨59, false, (3930676617/6250000000)⟩, ⟨58, false, (218967/250000)⟩, ⟨15, false, (321244282929/500000000000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨29, false, (232219565267/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (179912287709/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 24, 32, 34, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 92, 93, 94, 96, 100, 101, 102, 103, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [21, 44, 49, 52, 12, 60, 11], ⟨127, true, (96111/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [20, 39, 42, 19, 14, 13, 62], ⟨237, true, (14873/100000)⟩⟩, ⟨.polynomial 28, [14, 24], ⟨239, true, (63299/250000)⟩⟩, ⟨.polynomial 29, [9, 67, 50], ⟨13, true, (319109/1000000)⟩⟩, ⟨.polynomial 30, [69, 68, 7], ⟨15, true, (314443/1000000)⟩⟩, ⟨.polynomial 31, [10, 20, 44], ⟨58, true, (457433/1000000)⟩⟩, ⟨.polynomial 32, [4, 65, 58], ⟨234, true, (33473/100000)⟩⟩, ⟨.polynomial 33, [14, 64, 54], ⟨123, true, (338573/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (338573/1000000)⟩, ⟨234, true, (33473/100000)⟩, ⟨58, true, (457433/1000000)⟩, ⟨15, true, (314443/1000000)⟩, ⟨13, true, (319109/1000000)⟩, ⟨239, true, (63299/250000)⟩, ⟨237, true, (14873/100000)⟩, ⟨127, true, (96111/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [24, 65, 11], ⟨125, true, (367711/1000000)⟩⟩, ⟨.polynomial 0, [13, 48, 47], ⟨158, true, (411709/1000000)⟩⟩, ⟨.polynomial 35, [11, 49, 12], ⟨568, true, (365053/1000000)⟩⟩, ⟨.polynomial 1, [81, 25, 78, 77, 46], ⟨25, true, (218631/1000000)⟩⟩, ⟨.polynomial 2, [5, 62, 4, 66, 32], ⟨235, true, (315781/1000000)⟩⟩, ⟨.polynomial 36, [5, 61, 74, 63, 40], ⟨138, true, (192391/1000000)⟩⟩, ⟨.polynomial 4, [7, 59, 74, 68, 34], ⟨245, true, (14391/62500)⟩⟩, ⟨.polynomial 37, [81, 60, 10, 69, 24], ⟨45, true, (3461/15625)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (3461/15625)⟩, ⟨245, true, (14391/62500)⟩, ⟨138, true, (192391/1000000)⟩, ⟨235, true, (315781/1000000)⟩, ⟨25, true, (218631/1000000)⟩, ⟨568, true, (365053/1000000)⟩, ⟨158, true, (411709/1000000)⟩, ⟨125, true, (367711/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [82, 58, 30, 70, 50], ⟨359, true, (8657/40000)⟩⟩, ⟨.polynomial 38, [11, 59, 31, 60, 51], ⟨589, true, (27893/250000)⟩⟩, ⟨.polynomial 9, [10, 58, 74, 68, 41], ⟨139, true, (111571/500000)⟩⟩, ⟨.polynomial 39, [72, 59, 0, 64, 28], ⟨149, true, (55401/500000)⟩⟩, ⟨.polynomial 10, [12, 85, 67, 8, 77, 86, 52], ⟨236, true, (158019/1000000)⟩⟩, ⟨.polynomial 12, [8, 85, 71, 90, 13, 86, 44], ⟨36, true, (17079/125000)⟩⟩, ⟨.polynomial 13, [76, 86, 67, 0, 75, 87, 31], ⟨46, true, (130631/1000000)⟩⟩, ⟨.polynomial 40, [73, 85, 70, 37, 31, 86, 58], ⟨156, true, (129013/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (129013/1000000)⟩, ⟨46, true, (130631/1000000)⟩, ⟨36, true, (17079/125000)⟩, ⟨236, true, (158019/1000000)⟩, ⟨149, true, (55401/500000)⟩, ⟨139, true, (111571/500000)⟩, ⟨589, true, (27893/250000)⟩, ⟨359, true, (8657/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [78, 23, 69, 22, 74, 83, 44], ⟨257, true, (40901/200000)⟩⟩, ⟨.polynomial 41, [15, 22, 11, 35, 73, 81, 34], ⟨289, true, (301031/1000000)⟩⟩, ⟨.polynomial 16, [91, 7, 88, 76, 40, 73, 62], ⟨569, true, (3109/20000)⟩⟩, ⟨.polynomial 42, [7, 6, 83, 27, 85, 74, 52], ⟨369, true, (33879/200000)⟩⟩, ⟨.polynomial 43, [96, 1, 2, 93, 95, 17, 57], ⟨256, true, (20771/125000)⟩⟩, ⟨.polynomial 18, [95, 67, 24, 75, 25, 68, 38], ⟨78, true, (7533/50000)⟩⟩, ⟨.polynomial 44, [17, 68, 21, 76, 22, 69, 39], ⟨278, true, (131833/1000000)⟩⟩, ⟨.polynomial 20, [9, 93, 3], ⟨39, true, (399027/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (399027/1000000)⟩, ⟨278, true, (131833/1000000)⟩, ⟨78, true, (7533/50000)⟩, ⟨256, true, (20771/125000)⟩, ⟨369, true, (33879/200000)⟩, ⟨569, true, (3109/20000)⟩, ⟨289, true, (301031/1000000)⟩, ⟨257, true, (40901/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [97, 94, 5], ⟨59, true, (6829/20000)⟩⟩, ⟨.polynomial 23, [12, 90, 80], ⟨123, true, (344019/1000000)⟩⟩, ⟨.polynomial 24, [5, 91, 10], ⟨125, true, (388181/1000000)⟩⟩, ⟨.polynomial 25, [10, 4, 74], ⟨258, true, (214669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 91, 98, 105, 102, 23, 19], ⟨356, true, (60001/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 84, 101, 15, 7, 83, 75], ⟨678, true, (50611/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [71, 55, 102, 15, 108, 31, 4], ⟨236, true, (10441/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [69, 12, 101, 104, 105, 7], ⟨36, true, (138041/1000000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (138041/1000000)⟩, ⟨236, true, (10441/62500)⟩, ⟨678, true, (50611/500000)⟩, ⟨356, true, (60001/200000)⟩, ⟨258, true, (214669/500000)⟩, ⟨125, true, (388181/1000000)⟩, ⟨123, true, (344019/1000000)⟩, ⟨59, true, (6829/20000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨36, true, (138041/1000000)⟩, ⟨236, true, (10441/62500)⟩, ⟨678, true, (50611/500000)⟩, ⟨356, true, (60001/200000)⟩, ⟨258, true, (214669/500000)⟩, ⟨125, true, (388181/1000000)⟩, ⟨123, true, (344019/1000000)⟩, ⟨59, true, (6829/20000)⟩, ⟨278, true, (131833/1000000)⟩, ⟨78, true, (7533/50000)⟩, ⟨256, true, (20771/125000)⟩, ⟨46, true, (130631/1000000)⟩, ⟨589, true, (27893/250000)⟩, ⟨45, true, (3461/15625)⟩, ⟨245, true, (14391/62500)⟩, ⟨25, true, (218631/1000000)⟩, ⟨568, true, (365053/1000000)⟩, ⟨234, true, (33473/100000)⟩, ⟨237, true, (14873/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨147, true, (981/6250)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 17, 22, 24, 25, 28, 29, 33, 38, 49, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [31, 52, 58, 18, 15, 65, 13], ⟨57, true, (264837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [32, 53, 59, 19, 6, 51, 46], ⟨157, true, (57207/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [31, 49, 59, 3, 16, 56, 47], ⟨456, true, (2111/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [32, 50, 60, 4, 8, 53], ⟨156, true, (131527/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [31, 45, 12, 62, 14, 1, 20], ⟨567, true, (97701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [29, 49, 54, 57, 11, 64, 10], ⟨127, true, (39447/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [28, 44, 47, 27, 23, 12, 66], ⟨237, true, (155051/1000000)⟩⟩, ⟨.polynomial 28, [13, 32], ⟨239, true, (260389/1000000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (260389/1000000)⟩, ⟨237, true, (155051/1000000)⟩, ⟨127, true, (39447/100000)⟩, ⟨567, true, (97701/500000)⟩, ⟨156, true, (131527/1000000)⟩, ⟨456, true, (2111/12500)⟩, ⟨157, true, (57207/250000)⟩, ⟨57, true, (264837/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [8, 71, 55], ⟨13, true, (324041/1000000)⟩⟩, ⟨.polynomial 30, [73, 72, 5], ⟨15, true, (317527/1000000)⟩⟩, ⟨.polynomial 31, [9, 19, 49], ⟨58, true, (508497/1000000)⟩⟩, ⟨.polynomial 32, [4, 69, 63], ⟨234, true, (341051/1000000)⟩⟩, ⟨.polynomial 33, [13, 69, 59], ⟨123, true, (11033/31250)⟩⟩, ⟨.polynomial 34, [23, 70, 9], ⟨125, true, (78139/200000)⟩⟩, ⟨.polynomial 0, [12, 53, 52], ⟨158, true, (103707/250000)⟩⟩, ⟨.polynomial 35, [10, 54, 17], ⟨568, true, (48703/125000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (48703/125000)⟩, ⟨158, true, (103707/250000)⟩, ⟨125, true, (78139/200000)⟩, ⟨123, true, (11033/31250)⟩, ⟨234, true, (341051/1000000)⟩, ⟨58, true, (508497/1000000)⟩, ⟨15, true, (317527/1000000)⟩, ⟨13, true, (324041/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [85, 23, 82, 81, 52], ⟨25, true, (27451/125000)⟩⟩, ⟨.polynomial 2, [5, 67, 4, 71, 40], ⟨235, true, (5068/15625)⟩⟩, ⟨.polynomial 36, [5, 66, 78, 68, 48], ⟨138, true, (24723/125000)⟩⟩, ⟨.polynomial 4, [7, 64, 78, 73, 42], ⟨245, true, (231239/1000000)⟩⟩, ⟨.polynomial 45, [3, 32, 27, 24, 53], ⟨259, true, (48837/250000)⟩⟩, ⟨.polynomial 37, [86, 66, 11, 75, 40], ⟨45, true, (222697/1000000)⟩⟩, ⟨.polynomial 38, [11, 64, 29, 65, 57], ⟨589, true, (120003/1000000)⟩⟩, ⟨.polynomial 9, [10, 63, 79, 73, 49], ⟨139, true, (224807/1000000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (224807/1000000)⟩, ⟨589, true, (120003/1000000)⟩, ⟨45, true, (222697/1000000)⟩, ⟨259, true, (48837/250000)⟩, ⟨245, true, (231239/1000000)⟩, ⟨138, true, (24723/125000)⟩, ⟨235, true, (5068/15625)⟩, ⟨25, true, (27451/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 46, [12, 87, 77, 92, 11, 35, 52], ⟨36, true, (47/320)⟩⟩, ⟨.polynomial 13, [79, 88, 70, 0, 78, 89, 44], ⟨46, true, (2071/15625)⟩⟩, ⟨.polynomial 40, [76, 87, 73, 33, 29, 88, 62], ⟨156, true, (16593/125000)⟩⟩, ⟨.polynomial 14, [81, 21, 72, 20, 77, 85, 50], ⟨257, true, (208721/1000000)⟩⟩, ⟨.polynomial 41, [13, 20, 9, 7, 76, 84, 47], ⟨289, true, (62273/200000)⟩⟩, ⟨.polynomial 16, [93, 5, 90, 79, 36, 76, 66], ⟨569, true, (156921/1000000)⟩⟩, ⟨.polynomial 47, [80, 88, 16, 82, 17, 74, 60], ⟨147, true, (15863/100000)⟩⟩, ⟨.polynomial 43, [98, 1, 2, 95, 97, 15, 63], ⟨256, true, (87631/500000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (87631/500000)⟩, ⟨147, true, (15863/100000)⟩, ⟨569, true, (156921/1000000)⟩, ⟨289, true, (62273/200000)⟩, ⟨257, true, (208721/1000000)⟩, ⟨156, true, (16593/125000)⟩, ⟨46, true, (2071/15625)⟩, ⟨36, true, (47/320)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (87631/500000)⟩, ⟨147, true, (15863/100000)⟩, ⟨569, true, (156921/1000000)⟩, ⟨257, true, (208721/1000000)⟩, ⟨156, true, (16593/125000)⟩, ⟨46, true, (2071/15625)⟩, ⟨36, true, (47/320)⟩, ⟨589, true, (120003/1000000)⟩, ⟨45, true, (222697/1000000)⟩, ⟨245, true, (231239/1000000)⟩, ⟨235, true, (5068/15625)⟩, ⟨25, true, (27451/125000)⟩, ⟨568, true, (48703/125000)⟩, ⟨125, true, (78139/200000)⟩, ⟨123, true, (11033/31250)⟩, ⟨234, true, (341051/1000000)⟩, ⟨15, true, (317527/1000000)⟩, ⟨13, true, (324041/1000000)⟩, ⟨237, true, (155051/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 19, 20, 22, 23, 25, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [63, 37, 16, 45, 17, 38, 19], ⟨78, true, (75847/500000)⟩⟩, ⟨.polynomial 44, [11, 38, 14, 46, 15, 39, 20], ⟨278, true, (137771/1000000)⟩⟩, ⟨.polynomial 48, [8, 63, 48], ⟨13, true, (2663/8000)⟩⟩, ⟨.polynomial 21, [65, 63, 5], ⟨59, true, (342921/1000000)⟩⟩, ⟨.polynomial 24, [4, 60, 8], ⟨125, true, (200503/500000)⟩⟩, ⟨.polynomial 25, [8, 3, 43], ⟨258, true, (109873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [42, 52, 67, 12, 5, 51, 43], ⟨678, true, (10137/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [40, 27, 68, 12, 74, 22, 21], ⟨236, true, (42523/250000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (42523/250000)⟩, ⟨678, true, (10137/100000)⟩, ⟨258, true, (109873/250000)⟩, ⟨125, true, (200503/500000)⟩, ⟨59, true, (342921/1000000)⟩, ⟨13, true, (2663/8000)⟩, ⟨278, true, (137771/1000000)⟩, ⟨78, true, (75847/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [38, 59, 65, 26, 19, 71, 16], ⟨57, true, (132877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [39, 60, 66, 27, 4, 58, 53], ⟨157, true, (230677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [38, 56, 66, 2, 19, 63, 54], ⟨456, true, (8451/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [39, 57, 67, 3, 6, 60], ⟨156, true, (33339/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [38, 52, 10, 69, 12, 1, 24], ⟨567, true, (50433/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [36, 56, 61, 64, 27, 71, 8], ⟨127, true, (402459/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [35, 51, 54, 15, 29, 28, 73], ⟨237, true, (31397/200000)⟩⟩, ⟨.polynomial 28, [29, 39], ⟨239, true, (267229/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (267229/1000000)⟩, ⟨237, true, (31397/200000)⟩, ⟨127, true, (402459/1000000)⟩, ⟨567, true, (50433/250000)⟩, ⟨156, true, (33339/250000)⟩, ⟨456, true, (8451/50000)⟩, ⟨157, true, (230677/1000000)⟩, ⟨57, true, (132877/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [78, 77, 4], ⟨15, true, (79839/250000)⟩⟩, ⟨.polynomial 31, [8, 16, 55], ⟨58, true, (31903/62500)⟩⟩, ⟨.polynomial 32, [3, 75, 69], ⟨234, true, (68597/200000)⟩⟩, ⟨.polynomial 33, [11, 75, 65], ⟨123, true, (89023/250000)⟩⟩, ⟨.polynomial 34, [20, 76, 8], ⟨125, true, (200809/500000)⟩⟩, ⟨.polynomial 0, [11, 59, 58], ⟨158, true, (416677/1000000)⟩⟩, ⟨.polynomial 35, [9, 60, 15], ⟨568, true, (198051/500000)⟩⟩, ⟨.polynomial 1, [90, 19, 87, 86, 58], ⟨25, true, (109887/500000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (109887/500000)⟩, ⟨568, true, (198051/500000)⟩, ⟨158, true, (416677/1000000)⟩, ⟨125, true, (200809/500000)⟩, ⟨123, true, (89023/250000)⟩, ⟨234, true, (68597/200000)⟩, ⟨58, true, (31903/62500)⟩, ⟨15, true, (79839/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [5, 73, 4, 77, 46], ⟨235, true, (13061/40000)⟩⟩, ⟨.polynomial 36, [5, 72, 84, 74, 54], ⟨138, true, (39783/200000)⟩⟩, ⟨.polynomial 4, [7, 70, 84, 79, 48], ⟨245, true, (11577/50000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 59], ⟨259, true, (202181/1000000)⟩⟩, ⟨.polynomial 37, [91, 72, 11, 81, 47], ⟨45, true, (44681/200000)⟩⟩, ⟨.polynomial 38, [11, 70, 25, 71, 63], ⟨589, true, (60243/500000)⟩⟩, ⟨.polynomial 8, [9, 76, 86, 79, 58], ⟨156, true, (133443/1000000)⟩⟩, ⟨.polynomial 9, [11, 70, 86, 80, 56], ⟨139, true, (56289/250000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (56289/250000)⟩, ⟨156, true, (133443/1000000)⟩, ⟨589, true, (60243/500000)⟩, ⟨45, true, (44681/200000)⟩, ⟨259, true, (202181/1000000)⟩, ⟨245, true, (11577/50000)⟩, ⟨138, true, (39783/200000)⟩, ⟨235, true, (13061/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [13, 93, 84, 98, 12, 37, 59], ⟨36, true, (74161/500000)⟩⟩, ⟨.polynomial 13, [86, 94, 77, 0, 85, 95, 52], ⟨46, true, (66407/500000)⟩⟩, ⟨.polynomial 14, [87, 20, 78, 19, 83, 91, 56], ⟨257, true, (105799/500000)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 82, 90, 54], ⟨289, true, (318177/1000000)⟩⟩, ⟨.polynomial 16, [98, 4, 96, 85, 32, 82, 72], ⟨569, true, (7859/50000)⟩⟩, ⟨.polynomial 47, [86, 94, 16, 88, 17, 80, 66], ⟨147, true, (160363/1000000)⟩⟩, ⟨.polynomial 43, [103, 1, 2, 100, 102, 15, 69], ⟨256, true, (178079/1000000)⟩⟩, ⟨.polynomial 18, [102, 76, 22, 84, 36, 77, 58], ⟨78, true, (153069/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (153069/1000000)⟩, ⟨256, true, (178079/1000000)⟩, ⟨147, true, (160363/1000000)⟩, ⟨569, true, (7859/50000)⟩, ⟨289, true, (318177/1000000)⟩, ⟨257, true, (105799/500000)⟩, ⟨46, true, (66407/500000)⟩, ⟨36, true, (74161/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨78, true, (153069/1000000)⟩, ⟨256, true, (178079/1000000)⟩, ⟨147, true, (160363/1000000)⟩, ⟨569, true, (7859/50000)⟩, ⟨257, true, (105799/500000)⟩, ⟨46, true, (66407/500000)⟩, ⟨36, true, (74161/500000)⟩, ⟨156, true, (133443/1000000)⟩, ⟨589, true, (60243/500000)⟩, ⟨45, true, (44681/200000)⟩, ⟨245, true, (11577/50000)⟩, ⟨235, true, (13061/40000)⟩, ⟨25, true, (109887/500000)⟩, ⟨568, true, (198051/500000)⟩, ⟨125, true, (200809/500000)⟩, ⟨123, true, (89023/250000)⟩, ⟨234, true, (68597/200000)⟩, ⟨237, true, (31397/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 25, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [11, 36, 14, 44, 15, 37, 18], ⟨278, true, (34963/250000)⟩⟩, ⟨.polynomial 48, [7, 61, 46], ⟨13, true, (167161/500000)⟩⟩, ⟨.polynomial 21, [63, 61, 5], ⟨59, true, (17159/50000)⟩⟩, ⟨.polynomial 24, [4, 58, 10], ⟨125, true, (202261/500000)⟩⟩, ⟨.polynomial 25, [8, 3, 41], ⟨258, true, (8889/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [40, 50, 65, 11, 5, 49, 41], ⟨678, true, (50783/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [38, 25, 66, 11, 72, 22, 21], ⟨236, true, (170967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [36, 57, 63, 24, 19, 69, 16], ⟨57, true, (266037/1000000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (266037/1000000)⟩, ⟨236, true, (170967/1000000)⟩, ⟨678, true, (50783/500000)⟩, ⟨258, true, (8889/20000)⟩, ⟨125, true, (202261/500000)⟩, ⟨59, true, (17159/50000)⟩, ⟨13, true, (167161/500000)⟩, ⟨278, true, (34963/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [37, 58, 64, 25, 4, 56, 51], ⟨157, true, (14449/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [36, 54, 64, 2, 19, 61, 52], ⟨456, true, (169063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [37, 55, 65, 3, 6, 58], ⟨156, true, (133857/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [36, 50, 10, 67, 12, 1, 24], ⟨567, true, (203103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [34, 54, 59, 62, 27, 69, 8], ⟨127, true, (80997/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [33, 49, 52, 15, 29, 28, 71], ⟨237, true, (157611/1000000)⟩⟩, ⟨.polynomial 28, [29, 37], ⟨239, true, (269527/1000000)⟩⟩, ⟨.polynomial 30, [76, 75, 4], ⟨15, true, (319857/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (319857/1000000)⟩, ⟨239, true, (269527/1000000)⟩, ⟨237, true, (157611/1000000)⟩, ⟨127, true, (80997/200000)⟩, ⟨567, true, (203103/1000000)⟩, ⟨156, true, (133857/1000000)⟩, ⟨456, true, (169063/1000000)⟩, ⟨157, true, (14449/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [8, 16, 53], ⟨58, true, (256053/500000)⟩⟩, ⟨.polynomial 32, [3, 73, 67], ⟨234, true, (343611/1000000)⟩⟩, ⟨.polynomial 33, [11, 73, 63], ⟨123, true, (356967/1000000)⟩⟩, ⟨.polynomial 34, [20, 74, 8], ⟨125, true, (50617/125000)⟩⟩, ⟨.polynomial 0, [11, 57, 56], ⟨158, true, (13037/31250)⟩⟩, ⟨.polynomial 35, [9, 58, 15], ⟨568, true, (397669/1000000)⟩⟩, ⟨.polynomial 1, [88, 19, 85, 84, 56], ⟨25, true, (219803/1000000)⟩⟩, ⟨.polynomial 2, [5, 71, 4, 75, 44], ⟨235, true, (327193/1000000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (327193/1000000)⟩, ⟨25, true, (219803/1000000)⟩, ⟨568, true, (397669/1000000)⟩, ⟨158, true, (13037/31250)⟩, ⟨125, true, (50617/125000)⟩, ⟨123, true, (356967/1000000)⟩, ⟨234, true, (343611/1000000)⟩, ⟨58, true, (256053/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [5, 70, 82, 72, 52], ⟨138, true, (199241/1000000)⟩⟩, ⟨.polynomial 4, [7, 68, 82, 77, 46], ⟨245, true, (115819/500000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 57], ⟨259, true, (204379/1000000)⟩⟩, ⟨.polynomial 37, [89, 70, 11, 79, 45], ⟨45, true, (223599/1000000)⟩⟩, ⟨.polynomial 38, [11, 68, 25, 69, 61], ⟨589, true, (120757/1000000)⟩⟩, ⟨.polynomial 8, [9, 74, 84, 77, 56], ⟨156, true, (33479/250000)⟩⟩, ⟨.polynomial 9, [11, 68, 84, 78, 54], ⟨139, true, (28157/125000)⟩⟩, ⟨.polynomial 46, [13, 91, 82, 96, 12, 36, 57], ⟨36, true, (74317/500000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (74317/500000)⟩, ⟨139, true, (28157/125000)⟩, ⟨156, true, (33479/250000)⟩, ⟨589, true, (120757/1000000)⟩, ⟨45, true, (223599/1000000)⟩, ⟨259, true, (204379/1000000)⟩, ⟨245, true, (115819/500000)⟩, ⟨138, true, (199241/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [84, 92, 75, 0, 83, 93, 50], ⟨46, true, (132873/1000000)⟩⟩, ⟨.polynomial 14, [85, 20, 76, 19, 81, 89, 54], ⟨257, true, (21251/100000)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 80, 88, 52], ⟨289, true, (320393/1000000)⟩⟩, ⟨.polynomial 16, [96, 4, 94, 83, 32, 80, 70], ⟨569, true, (9827/62500)⟩⟩, ⟨.polynomial 47, [84, 92, 16, 86, 17, 78, 64], ⟨147, true, (160883/1000000)⟩⟩, ⟨.polynomial 43, [101, 1, 2, 98, 100, 15, 67], ⟨256, true, (178819/1000000)⟩⟩, ⟨.polynomial 18, [100, 74, 22, 82, 36, 75, 56], ⟨78, true, (3833/25000)⟩⟩, ⟨.polynomial 44, [15, 75, 19, 83, 20, 76, 57], ⟨278, true, (140479/1000000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (140479/1000000)⟩, ⟨78, true, (3833/25000)⟩, ⟨256, true, (178819/1000000)⟩, ⟨147, true, (160883/1000000)⟩, ⟨569, true, (9827/62500)⟩, ⟨289, true, (320393/1000000)⟩, ⟨257, true, (21251/100000)⟩, ⟨46, true, (132873/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨278, true, (140479/1000000)⟩, ⟨78, true, (3833/25000)⟩, ⟨256, true, (178819/1000000)⟩, ⟨147, true, (160883/1000000)⟩, ⟨569, true, (9827/62500)⟩, ⟨257, true, (21251/100000)⟩, ⟨46, true, (132873/1000000)⟩, ⟨36, true, (74317/500000)⟩, ⟨156, true, (33479/250000)⟩, ⟨589, true, (120757/1000000)⟩, ⟨45, true, (223599/1000000)⟩, ⟨245, true, (115819/500000)⟩, ⟨25, true, (219803/1000000)⟩, ⟨568, true, (397669/1000000)⟩, ⟨123, true, (356967/1000000)⟩, ⟨234, true, (343611/1000000)⟩, ⟨237, true, (157611/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 17, 18, 21, 22, 26, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [7, 59, 44], ⟨13, true, (167317/500000)⟩⟩, ⟨.polynomial 21, [61, 59, 5], ⟨59, true, (5363/15625)⟩⟩, ⟨.polynomial 24, [4, 56, 10], ⟨125, true, (81147/200000)⟩⟩, ⟨.polynomial 25, [8, 3, 39], ⟨258, true, (445989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 48, 63, 11, 5, 47, 39], ⟨678, true, (101601/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [36, 23, 64, 11, 70, 20, 19], ⟨236, true, (171221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [34, 55, 61, 22, 18, 67, 16], ⟨57, true, (133053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [35, 56, 62, 23, 4, 54, 49], ⟨157, true, (231359/1000000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (231359/1000000)⟩, ⟨57, true, (133053/500000)⟩, ⟨236, true, (171221/1000000)⟩, ⟨678, true, (101601/1000000)⟩, ⟨258, true, (445989/1000000)⟩, ⟨125, true, (81147/200000)⟩, ⟨59, true, (5363/15625)⟩, ⟨13, true, (167317/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 52, 62, 2, 19, 59, 50], ⟨456, true, (169077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [35, 53, 63, 3, 6, 56], ⟨156, true, (13403/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [34, 48, 10, 65, 12, 1, 23], ⟨567, true, (101723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [32, 52, 57, 60, 25, 67, 8], ⟨127, true, (405753/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [31, 47, 50, 15, 27, 26, 69], ⟨237, true, (789/5000)⟩⟩, ⟨.polynomial 28, [27, 35], ⟨239, true, (270189/1000000)⟩⟩, ⟨.polynomial 30, [74, 73, 4], ⟨15, true, (32003/100000)⟩⟩, ⟨.polynomial 31, [8, 16, 51], ⟨58, true, (256213/500000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (256213/500000)⟩, ⟨15, true, (32003/100000)⟩, ⟨239, true, (270189/1000000)⟩, ⟨237, true, (789/5000)⟩, ⟨127, true, (405753/1000000)⟩, ⟨567, true, (101723/500000)⟩, ⟨156, true, (13403/100000)⟩, ⟨456, true, (169077/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [3, 71, 65], ⟨234, true, (1719/5000)⟩⟩, ⟨.polynomial 33, [11, 71, 61], ⟨123, true, (357221/1000000)⟩⟩, ⟨.polynomial 34, [20, 72, 8], ⟨125, true, (405849/1000000)⟩⟩, ⟨.polynomial 0, [11, 55, 54], ⟨158, true, (417359/1000000)⟩⟩, ⟨.polynomial 35, [9, 56, 15], ⟨568, true, (398047/1000000)⟩⟩, ⟨.polynomial 1, [86, 19, 83, 82, 54], ⟨25, true, (219809/1000000)⟩⟩, ⟨.polynomial 2, [5, 69, 4, 73, 42], ⟨235, true, (10231/31250)⟩⟩, ⟨.polynomial 36, [5, 68, 80, 70, 50], ⟨138, true, (39867/200000)⟩⟩]
def state26 : List Endpoint := [⟨138, true, (39867/200000)⟩, ⟨235, true, (10231/31250)⟩, ⟨25, true, (219809/1000000)⟩, ⟨568, true, (398047/1000000)⟩, ⟨158, true, (417359/1000000)⟩, ⟨125, true, (405849/1000000)⟩, ⟨123, true, (357221/1000000)⟩, ⟨234, true, (1719/5000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [7, 66, 80, 75, 44], ⟨245, true, (231667/1000000)⟩⟩, ⟨.polynomial 45, [3, 34, 23, 21, 55], ⟨259, true, (205077/1000000)⟩⟩, ⟨.polynomial 37, [87, 68, 11, 77, 43], ⟨45, true, (111833/500000)⟩⟩, ⟨.polynomial 38, [11, 66, 25, 67, 59], ⟨589, true, (12081/100000)⟩⟩, ⟨.polynomial 8, [9, 72, 82, 75, 54], ⟨156, true, (67023/500000)⟩⟩, ⟨.polynomial 9, [11, 66, 82, 76, 52], ⟨139, true, (112643/500000)⟩⟩, ⟨.polynomial 46, [13, 89, 80, 94, 12, 36, 55], ⟨36, true, (148717/1000000)⟩⟩, ⟨.polynomial 13, [82, 90, 73, 0, 81, 91, 48], ⟨46, true, (16611/125000)⟩⟩]
def state27 : List Endpoint := [⟨46, true, (16611/125000)⟩, ⟨36, true, (148717/1000000)⟩, ⟨139, true, (112643/500000)⟩, ⟨156, true, (67023/500000)⟩, ⟨589, true, (12081/100000)⟩, ⟨45, true, (111833/500000)⟩, ⟨259, true, (205077/1000000)⟩, ⟨245, true, (231667/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [83, 20, 74, 19, 79, 87, 52], ⟨257, true, (212787/1000000)⟩⟩, ⟨.polynomial 41, [13, 19, 9, 7, 78, 86, 50], ⟨289, true, (160531/500000)⟩⟩, ⟨.polynomial 16, [94, 4, 92, 81, 32, 78, 68], ⟨569, true, (157243/1000000)⟩⟩, ⟨.polynomial 47, [82, 90, 16, 84, 17, 76, 62], ⟨147, true, (40257/250000)⟩⟩, ⟨.polynomial 43, [99, 1, 2, 96, 98, 15, 65], ⟨256, true, (44753/250000)⟩⟩, ⟨.polynomial 18, [98, 72, 22, 80, 36, 73, 54], ⟨78, true, (153383/1000000)⟩⟩, ⟨.polynomial 44, [15, 73, 19, 81, 20, 74, 55], ⟨278, true, (28131/200000)⟩⟩, ⟨.polynomial 48, [8, 98, 83], ⟨13, true, (334717/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (334717/1000000)⟩, ⟨278, true, (28131/200000)⟩, ⟨78, true, (153383/1000000)⟩, ⟨256, true, (44753/250000)⟩, ⟨147, true, (40257/250000)⟩, ⟨569, true, (157243/1000000)⟩, ⟨289, true, (160531/500000)⟩, ⟨257, true, (212787/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨13, true, (334717/1000000)⟩, ⟨278, true, (28131/200000)⟩, ⟨78, true, (153383/1000000)⟩, ⟨256, true, (44753/250000)⟩, ⟨147, true, (40257/250000)⟩, ⟨569, true, (157243/1000000)⟩, ⟨257, true, (212787/1000000)⟩, ⟨46, true, (16611/125000)⟩, ⟨36, true, (148717/1000000)⟩, ⟨156, true, (67023/500000)⟩, ⟨589, true, (12081/100000)⟩, ⟨45, true, (111833/500000)⟩, ⟨245, true, (231667/1000000)⟩, ⟨25, true, (219809/1000000)⟩, ⟨568, true, (398047/1000000)⟩, ⟨123, true, (357221/1000000)⟩, ⟨234, true, (1719/5000)⟩, ⟨237, true, (789/5000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [61, 59, 5], ⟨59, true, (343243/1000000)⟩⟩, ⟨.polynomial 24, [4, 56, 10], ⟨125, true, (203029/500000)⟩⟩, ⟨.polynomial 25, [8, 3, 39], ⟨258, true, (223221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [38, 48, 63, 11, 5, 47, 39], ⟨678, true, (10161/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [36, 23, 64, 11, 70, 20, 19], ⟨236, true, (5353/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [34, 55, 61, 22, 18, 67, 16], ⟨57, true, (266127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [35, 56, 62, 23, 4, 54, 49], ⟨157, true, (115703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [34, 52, 62, 2, 19, 59, 50], ⟨456, true, (169081/1000000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (169081/1000000)⟩, ⟨157, true, (115703/500000)⟩, ⟨57, true, (266127/1000000)⟩, ⟨236, true, (5353/31250)⟩, ⟨678, true, (10161/100000)⟩, ⟨258, true, (223221/500000)⟩, ⟨125, true, (203029/500000)⟩, ⟨59, true, (343243/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [35, 53, 63, 3, 6, 56], ⟨156, true, (33519/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [34, 48, 10, 65, 12, 1, 23], ⟨567, true, (203531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [32, 52, 57, 60, 25, 67, 8], ⟨127, true, (40597/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [31, 47, 50, 15, 27, 26, 69], ⟨237, true, (4933/31250)⟩⟩, ⟨.polynomial 28, [27, 35], ⟨239, true, (135191/500000)⟩⟩, ⟨.polynomial 30, [74, 73, 4], ⟨15, true, (80019/250000)⟩⟩, ⟨.polynomial 31, [8, 16, 51], ⟨58, true, (51251/100000)⟩⟩, ⟨.polynomial 32, [3, 71, 65], ⟨234, true, (21491/62500)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (21491/62500)⟩, ⟨58, true, (51251/100000)⟩, ⟨15, true, (80019/250000)⟩, ⟨239, true, (135191/500000)⟩, ⟨237, true, (4933/31250)⟩, ⟨127, true, (40597/100000)⟩, ⟨567, true, (203531/1000000)⟩, ⟨156, true, (33519/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [11, 71, 61], ⟨123, true, (22331/62500)⟩⟩, ⟨.polynomial 34, [20, 72, 8], ⟨125, true, (50761/125000)⟩⟩, ⟨.polynomial 0, [11, 55, 54], ⟨158, true, (208703/500000)⟩⟩, ⟨.polynomial 35, [9, 56, 15], ⟨568, true, (398141/1000000)⟩⟩, ⟨.polynomial 1, [86, 19, 83, 82, 54], ⟨25, true, (21981/100000)⟩⟩, ⟨.polynomial 2, [5, 69, 4, 73, 42], ⟨235, true, (327451/1000000)⟩⟩, ⟨.polynomial 36, [5, 68, 80, 70, 50], ⟨138, true, (199363/1000000)⟩⟩, ⟨.polynomial 4, [7, 66, 80, 75, 44], ⟨245, true, (57919/250000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (57919/250000)⟩, ⟨138, true, (199363/1000000)⟩, ⟨235, true, (327451/1000000)⟩, ⟨25, true, (21981/100000)⟩, ⟨568, true, (398141/1000000)⟩, ⟨158, true, (208703/500000)⟩, ⟨125, true, (50761/125000)⟩, ⟨123, true, (22331/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [3, 34, 23, 21, 55], ⟨259, true, (102637/500000)⟩⟩, ⟨.polynomial 37, [87, 68, 11, 77, 43], ⟨45, true, (55921/250000)⟩⟩, ⟨.polynomial 38, [11, 66, 25, 67, 59], ⟨589, true, (120823/1000000)⟩⟩, ⟨.polynomial 8, [9, 72, 82, 75, 54], ⟨156, true, (419/3125)⟩⟩, ⟨.polynomial 9, [11, 66, 82, 76, 52], ⟨139, true, (112647/500000)⟩⟩, ⟨.polynomial 46, [13, 89, 80, 94, 12, 36, 55], ⟨36, true, (7437/50000)⟩⟩, ⟨.polynomial 13, [82, 90, 73, 0, 81, 91, 48], ⟨46, true, (132893/1000000)⟩⟩, ⟨.polynomial 14, [83, 20, 74, 19, 79, 87, 52], ⟨257, true, (42573/200000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (42573/200000)⟩, ⟨46, true, (132893/1000000)⟩, ⟨36, true, (7437/50000)⟩, ⟨139, true, (112647/500000)⟩, ⟨156, true, (419/3125)⟩, ⟨589, true, (120823/1000000)⟩, ⟨45, true, (55921/250000)⟩, ⟨259, true, (102637/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [13, 19, 9, 7, 78, 86, 50], ⟨289, true, (321253/1000000)⟩⟩, ⟨.polynomial 16, [94, 4, 92, 81, 32, 78, 68], ⟨569, true, (78623/500000)⟩⟩, ⟨.polynomial 47, [82, 90, 16, 84, 17, 76, 62], ⟨147, true, (161067/1000000)⟩⟩, ⟨.polynomial 43, [99, 1, 2, 96, 98, 15, 65], ⟨256, true, (179063/1000000)⟩⟩, ⟨.polynomial 18, [98, 72, 22, 80, 36, 73, 54], ⟨78, true, (153399/1000000)⟩⟩, ⟨.polynomial 44, [15, 73, 19, 81, 20, 74, 55], ⟨278, true, (4397/31250)⟩⟩, ⟨.polynomial 21, [99, 97, 4], ⟨59, true, (171623/500000)⟩⟩, ⟨.polynomial 24, [3, 94, 11], ⟨125, true, (406143/1000000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (406143/1000000)⟩, ⟨59, true, (171623/500000)⟩, ⟨278, true, (4397/31250)⟩, ⟨78, true, (153399/1000000)⟩, ⟨256, true, (179063/1000000)⟩, ⟨147, true, (161067/1000000)⟩, ⟨569, true, (78623/500000)⟩, ⟨289, true, (321253/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨125, true, (406143/1000000)⟩, ⟨59, true, (171623/500000)⟩, ⟨278, true, (4397/31250)⟩, ⟨78, true, (153399/1000000)⟩, ⟨256, true, (179063/1000000)⟩, ⟨147, true, (161067/1000000)⟩, ⟨257, true, (42573/200000)⟩, ⟨46, true, (132893/1000000)⟩, ⟨36, true, (7437/50000)⟩, ⟨589, true, (120823/1000000)⟩, ⟨45, true, (55921/250000)⟩, ⟨245, true, (57919/250000)⟩, ⟨25, true, (21981/100000)⟩, ⟨568, true, (398141/1000000)⟩, ⟨123, true, (22331/62500)⟩, ⟨234, true, (21491/62500)⟩, ⟨237, true, (4933/31250)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨345, false, (232927323853/500000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨125, false, (808953709663/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨45, false, (32934439117/50000000000)⟩, ⟨39, false, (205902690783/250000000000)⟩, ⟨13, false, (652153039059/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (552578987073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 16, 19, 20, 23, 24, 28, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [6, 2, 36], ⟨258, true, (446569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [35, 45, 60, 9, 4, 44, 36], ⟨678, true, (101613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [33, 20, 61, 9, 67, 17, 16], ⟨236, true, (85659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [31, 52, 58, 19, 15, 64, 13], ⟨57, true, (66533/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [32, 53, 59, 20, 4, 51, 46], ⟨157, true, (115709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [31, 49, 59, 2, 16, 56, 47], ⟨456, true, (169083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [32, 50, 60, 3, 6, 53], ⟨156, true, (16761/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [31, 45, 9, 62, 11, 1, 20], ⟨567, true, (203553/1000000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (203553/1000000)⟩, ⟨156, true, (16761/125000)⟩, ⟨456, true, (169083/1000000)⟩, ⟨157, true, (115709/500000)⟩, ⟨57, true, (66533/250000)⟩, ⟨236, true, (85659/500000)⟩, ⟨678, true, (101613/1000000)⟩, ⟨258, true, (446569/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [29, 49, 54, 57, 22, 64, 8], ⟨127, true, (25377/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [28, 44, 47, 14, 24, 23, 66], ⟨237, true, (9867/62500)⟩⟩, ⟨.polynomial 28, [24, 32], ⟨239, true, (135219/500000)⟩⟩, ⟨.polynomial 31, [7, 14, 47], ⟨58, true, (512531/1000000)⟩⟩, ⟨.polynomial 32, [2, 67, 61], ⟨234, true, (5373/15625)⟩⟩, ⟨.polynomial 33, [10, 67, 57], ⟨123, true, (178659/500000)⟩⟩, ⟨.polynomial 34, [18, 68, 7], ⟨125, true, (406151/1000000)⟩⟩, ⟨.polynomial 0, [10, 51, 50], ⟨158, true, (208709/500000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (208709/500000)⟩, ⟨125, true, (406151/1000000)⟩, ⟨123, true, (178659/500000)⟩, ⟨234, true, (5373/15625)⟩, ⟨58, true, (512531/1000000)⟩, ⟨239, true, (135219/500000)⟩, ⟨237, true, (9867/62500)⟩, ⟨127, true, (25377/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [8, 52, 14], ⟨568, true, (199083/500000)⟩⟩, ⟨.polynomial 1, [82, 18, 79, 78, 50], ⟨25, true, (219811/1000000)⟩⟩, ⟨.polynomial 2, [5, 65, 4, 69, 38], ⟨235, true, (81867/250000)⟩⟩, ⟨.polynomial 36, [5, 64, 76, 66, 46], ⟨138, true, (49843/250000)⟩⟩, ⟨.polynomial 45, [2, 29, 21, 19, 50], ⟨259, true, (205329/1000000)⟩⟩, ⟨.polynomial 38, [9, 60, 22, 61, 53], ⟨589, true, (60413/500000)⟩⟩, ⟨.polynomial 8, [7, 66, 76, 69, 48], ⟨156, true, (134089/1000000)⟩⟩, ⟨.polynomial 9, [9, 60, 76, 70, 46], ⟨139, true, (225297/1000000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (225297/1000000)⟩, ⟨156, true, (134089/1000000)⟩, ⟨589, true, (60413/500000)⟩, ⟨259, true, (205329/1000000)⟩, ⟨138, true, (49843/250000)⟩, ⟨235, true, (81867/250000)⟩, ⟨25, true, (219811/1000000)⟩, ⟨568, true, (199083/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [11, 83, 74, 88, 10, 31, 49], ⟨36, true, (37187/250000)⟩⟩, ⟨.polynomial 13, [76, 84, 67, 0, 75, 85, 42], ⟨46, true, (66447/500000)⟩⟩, ⟨.polynomial 14, [77, 17, 68, 16, 73, 81, 46], ⟨257, true, (26611/125000)⟩⟩, ⟨.polynomial 41, [11, 16, 7, 6, 72, 80, 44], ⟨289, true, (80327/250000)⟩⟩, ⟨.polynomial 16, [88, 4, 86, 75, 29, 72, 62], ⟨569, true, (157247/1000000)⟩⟩, ⟨.polynomial 47, [76, 84, 14, 78, 15, 70, 56], ⟨147, true, (80539/500000)⟩⟩, ⟨.polynomial 43, [93, 1, 2, 90, 92, 13, 59], ⟨256, true, (44769/250000)⟩⟩, ⟨.polynomial 44, [12, 66, 16, 74, 17, 67, 48], ⟨278, true, (140717/1000000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (140717/1000000)⟩, ⟨256, true, (44769/250000)⟩, ⟨147, true, (80539/500000)⟩, ⟨569, true, (157247/1000000)⟩, ⟨289, true, (80327/250000)⟩, ⟨257, true, (26611/125000)⟩, ⟨46, true, (66447/500000)⟩, ⟨36, true, (37187/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨278, true, (140717/1000000)⟩, ⟨256, true, (44769/250000)⟩, ⟨147, true, (80539/500000)⟩, ⟨569, true, (157247/1000000)⟩, ⟨257, true, (26611/125000)⟩, ⟨46, true, (66447/500000)⟩, ⟨156, true, (134089/1000000)⟩, ⟨589, true, (60413/500000)⟩, ⟨25, true, (219811/1000000)⟩, ⟨568, true, (199083/500000)⟩, ⟨123, true, (178659/500000)⟩, ⟨234, true, (5373/15625)⟩, ⟨237, true, (9867/62500)⟩, ⟨456, true, (169083/1000000)⟩, ⟨678, true, (101613/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨129, false, (468334494363/1000000000000)⟩, ⟨248, false, (32245575687/50000000000)⟩, ⟨124, false, (434639961383/500000000000)⟩, ⟨123, false, (130430261597/200000000000)⟩, ⟨235, false, (149837/200000)⟩, ⟨234, false, (64492991377/100000000000)⟩, ⟨89, false, (218967/250000)⟩, ⟨58, false, (218967/250000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26933312673/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (535898387597/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (39442943/390625000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 6, 9, 10, 14, 15, 18, 19, 22, 26, 30, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [50, 48, 3], ⟨59, true, (343247/1000000)⟩⟩, ⟨.polynomial 24, [2, 46, 7], ⟨125, true, (81233/200000)⟩⟩, ⟨.polynomial 25, [6, 2, 31], ⟨258, true, (89321/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [30, 19, 52, 8, 58, 14, 13], ⟨236, true, (42831/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,1, false⟩, [28, 44, 50, 16, 2, 42, 37], ⟨157, true, (231421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [27, 40, 50, 1, 3, 43], ⟨156, true, (134091/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [26, 37, 6, 52, 7, 19, 15], ⟨567, true, (203559/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [24, 35, 38, 9, 18, 17, 54], ⟨237, true, (157877/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (157877/1000000)⟩, ⟨567, true, (203559/1000000)⟩, ⟨156, true, (134091/1000000)⟩, ⟨157, true, (231421/1000000)⟩, ⟨236, true, (42831/250000)⟩, ⟨258, true, (89321/200000)⟩, ⟨125, true, (81233/200000)⟩, ⟨59, true, (343247/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [18, 27], ⟨239, true, (54091/200000)⟩⟩, ⟨.polynomial 32, [1, 55, 49], ⟨234, true, (343877/1000000)⟩⟩, ⟨.polynomial 33, [6, 55, 45], ⟨123, true, (89331/250000)⟩⟩, ⟨.polynomial 34, [12, 56, 5], ⟨125, true, (406167/1000000)⟩⟩, ⟨.polynomial 0, [7, 41, 40], ⟨158, true, (417421/1000000)⟩⟩, ⟨.polynomial 35, [6, 42, 27], ⟨568, true, (99543/250000)⟩⟩, ⟨.polynomial 36, [3, 50, 61, 52, 37], ⟨138, true, (99687/500000)⟩⟩, ⟨.polynomial 45, [23, 22, 14, 12, 41], ⟨259, true, (6417/31250)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (6417/31250)⟩, ⟨138, true, (99687/500000)⟩, ⟨568, true, (99543/250000)⟩, ⟨158, true, (417421/1000000)⟩, ⟨125, true, (406167/1000000)⟩, ⟨123, true, (89331/250000)⟩, ⟨234, true, (343877/1000000)⟩, ⟨239, true, (54091/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [4, 51, 61, 54, 38], ⟨156, true, (33523/250000)⟩⟩, ⟨.polynomial 46, [7, 66, 58, 71, 6, 22, 38], ⟨36, true, (148749/1000000)⟩⟩, ⟨.polynomial 41, [5, 9, 3, 2, 54, 62, 33], ⟨289, true, (80331/250000)⟩⟩, ⟨.polynomial 47, [57, 65, 7, 59, 8, 51, 42], ⟨147, true, (161081/1000000)⟩⟩, ⟨.polynomial 43, [73, 23, 1, 70, 72, 6, 45], ⟨256, true, (4477/25000)⟩⟩, ⟨.polynomial 48, [3, 70, 56], ⟨13, true, (334749/1000000)⟩⟩, ⟨.polynomial 49, [72, 71, 5], ⟨15, true, (80023/250000)⟩⟩, ⟨.polynomial 24, [2, 68, 6], ⟨125, true, (101543/250000)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (101543/250000)⟩, ⟨15, true, (80023/250000)⟩, ⟨13, true, (334749/1000000)⟩, ⟨256, true, (4477/25000)⟩, ⟨147, true, (161081/1000000)⟩, ⟨289, true, (80331/250000)⟩, ⟨36, true, (148749/1000000)⟩, ⟨156, true, (33523/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨125, true, (101543/250000)⟩, ⟨15, true, (80023/250000)⟩, ⟨13, true, (334749/1000000)⟩, ⟨147, true, (161081/1000000)⟩, ⟨123, true, (89331/250000)⟩, ⟨234, true, (343877/1000000)⟩, ⟨59, true, (343247/1000000)⟩, ⟨46, true, (66447/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨146, true, (77611/500000)⟩, ⟨148, false, (2307838287/3125000000)⟩, ⟨134, false, (216331448227/250000000000)⟩, ⟨14, false, (746349/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (534137708567/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (267234521103/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 4, 13, 14, 23, 29, 39, 40, 41, 42, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 79] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [12, 9, 30, 7, 33, 5, 4], ⟨236, true, (85663/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [11, 14, 17, 4, 6, 5, 30], ⟨237, true, (157879/1000000)⟩⟩, ⟨.polynomial 32, [0, 30, 25], ⟨234, true, (343879/1000000)⟩⟩, ⟨.polynomial 33, [2, 30, 21], ⟨123, true, (178663/500000)⟩⟩, ⟨.polynomial 2, [1, 25, 0, 28, 15], ⟨235, true, (13099/40000)⟩⟩, ⟨.polynomial 18, [37, 18, 6, 22, 7, 19, 13], ⟨78, true, (76703/500000)⟩⟩, ⟨.polynomial 44, [1, 19, 6, 23, 2, 20, 14], ⟨278, true, (140721/1000000)⟩⟩, ⟨.polynomial 50, [35, 0, 23], ⟨248, true, (326721/1000000)⟩⟩]
def state41 : List Endpoint := [⟨248, true, (326721/1000000)⟩, ⟨278, true, (140721/1000000)⟩, ⟨78, true, (76703/500000)⟩, ⟨235, true, (13099/40000)⟩, ⟨123, true, (178663/500000)⟩, ⟨234, true, (343879/1000000)⟩, ⟨237, true, (157879/1000000)⟩, ⟨236, true, (85663/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-343247/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-178663/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-326721/1000000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-76703/500000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (343247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((343247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (178663/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((178663/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (326721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((326721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨358, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (76703/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((76703/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31037/250000),(9047/20000)), ((31157/250000),(459969/1000000)), ((267587/500000),(873703/1000000)), ((265417/500000),(860467/1000000)), ((534999/1000000),(860467/1000000)), ((571297/1000000),(870349/1000000)), ((124631/1000000),(46563/125000)), ((22443/62500),(639753/1000000)), ((628063/1000000),(873703/1000000)), ((138777/500000),(630113/1000000)), ((101761/125000),1), ((31037/250000),(487269/1000000)), ((143159/1000000),(93721/200000)), ((75067/100000),1)]

def box0 : Box := [((31033/250000),(226329/500000)), ((62303/500000),(460219/1000000)), ((267549/500000),(218441/250000)), ((66351/125000),(430421/500000)), ((106939/200000),(860591/1000000)), ((571141/1000000),(870481/1000000)), ((31151/250000),(186611/500000)), ((89733/250000),(639917/1000000)), ((627327/1000000),(873791/1000000)), ((138661/500000),(630621/1000000)), ((813901/1000000),1), ((31033/250000),(97523/200000)), ((71463/500000),(468949/1000000)), ((150049/200000),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(106939/200000)⟩, ⟨0,12,false,(468949/1000000)⟩, ⟨1,2,true,(267549/500000)⟩, ⟨2,11,false,(97523/200000)⟩, ⟨3,12,true,(71463/500000)⟩, ⟨4,2,false,(218441/250000)⟩, ⟨5,10,true,(813901/1000000)⟩, ⟨6,4,false,(860591/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31033/250000),(452493/1000000)), ((62303/500000),(460219/1000000)), ((267549/500000),(218441/250000)), ((66351/125000),(430421/500000)), ((106939/200000),(860591/1000000)), ((571141/1000000),(435207/500000)), ((124617/1000000),(186611/500000)), ((179513/500000),(639839/1000000)), ((627327/1000000),(218441/250000)), ((138769/500000),(630621/1000000)), ((813901/1000000),1), ((31033/250000),(97523/200000)), ((71463/500000),(468949/1000000)), ((75043/100000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(435207/500000)⟩, ⟨7,13,true,(75043/100000)⟩, ⟨8,6,true,(124617/1000000)⟩, ⟨9,7,false,(639839/1000000)⟩, ⟨10,8,false,(218441/250000)⟩, ⟨11,9,true,(138769/500000)⟩, ⟨12,0,false,(452493/1000000)⟩, ⟨12,7,true,(179513/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31033/250000),(452493/1000000)), ((124617/1000000),(230029/500000)), ((267549/500000),(218441/250000)), ((265409/500000),(860591/1000000)), ((106939/200000),(860591/1000000)), ((114247/200000),(435207/500000)), ((124617/1000000),(74561/200000)), ((179513/500000),(639839/1000000)), ((627843/1000000),(218441/250000)), ((138769/500000),(630467/1000000)), ((813901/1000000),1), ((31033/250000),(97523/200000)), ((71463/500000),(468949/1000000)), ((75043/100000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(630467/1000000)⟩, ⟨14,6,false,(74561/200000)⟩, ⟨15,8,true,(627843/1000000)⟩, ⟨16,1,true,(124617/1000000)⟩, ⟨17,5,true,(114247/200000)⟩, ⟨18,3,false,(860591/1000000)⟩, ⟨19,1,false,(230029/500000)⟩, ⟨19,3,true,(265409/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31033/250000),(452493/1000000)), ((124617/1000000),(230029/500000)), ((535141/1000000),(873721/1000000)), ((265409/500000),(860591/1000000)), ((534819/1000000),(172101/200000)), ((114247/200000),(435207/500000)), ((124617/1000000),(74561/200000)), ((179513/500000),(639839/1000000)), ((627843/1000000),(218441/250000)), ((138769/500000),(630467/1000000)), ((25437/31250),1), ((31033/250000),(487359/1000000)), ((143099/1000000),(234349/500000)), ((75043/100000),1)]
def cutGroup3 : List Cut := [⟨0,4,true,(534819/1000000)⟩, ⟨0,12,false,(234349/500000)⟩, ⟨1,2,true,(535141/1000000)⟩, ⟨2,11,false,(487359/1000000)⟩, ⟨3,12,true,(143099/1000000)⟩, ⟨4,2,false,(873721/1000000)⟩, ⟨5,10,true,(25437/31250)⟩, ⟨6,4,false,(172101/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31033/250000),(452411/1000000)), ((124617/1000000),(230029/500000)), ((535141/1000000),(873721/1000000)), ((265409/500000),(860591/1000000)), ((534819/1000000),(172101/200000)), ((114247/200000),(870367/1000000)), ((124617/1000000),(186293/500000)), ((359049/1000000),(159947/250000)), ((627843/1000000),(873721/1000000)), ((138769/500000),(630207/1000000)), ((25437/31250),1), ((31033/250000),(487359/1000000)), ((143099/1000000),(234349/500000)), ((750613/1000000),1)]
def cutGroup4 : List Cut := [⟨7,5,false,(870367/1000000)⟩, ⟨7,13,true,(750613/1000000)⟩, ⟨9,7,false,(159947/250000)⟩, ⟨10,8,false,(873721/1000000)⟩, ⟨12,0,false,(452411/1000000)⟩, ⟨12,7,true,(359049/1000000)⟩, ⟨13,9,false,(630207/1000000)⟩, ⟨14,6,false,(186293/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31037/250000),(452411/1000000)), ((31157/250000),(91999/200000)), ((535141/1000000),(873721/1000000)), ((265417/500000),(172101/200000)), ((534819/1000000),(172101/200000)), ((285629/500000),(870367/1000000)), ((124617/1000000),(186293/500000)), ((359049/1000000),(159947/250000)), ((313969/500000),(873721/1000000)), ((138769/500000),(630207/1000000)), ((25437/31250),1), ((31037/250000),(487359/1000000)), ((143099/1000000),(234349/500000)), ((750613/1000000),1)]
def cutGroup5 : List Cut := [⟨15,8,true,(313969/500000)⟩, ⟨20,0,true,(31037/250000)⟩, ⟨21,11,true,(31037/250000)⟩, ⟨16,1,true,(31157/250000)⟩, ⟨17,5,true,(285629/500000)⟩, ⟨18,3,false,(172101/200000)⟩, ⟨19,1,false,(91999/200000)⟩, ⟨19,3,true,(265417/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31037/250000),(452411/1000000)), ((31157/250000),(91999/200000)), ((267587/500000),(873703/1000000)), ((265417/500000),(172101/200000)), ((534999/1000000),(860467/1000000)), ((285629/500000),(870367/1000000)), ((124617/1000000),(186293/500000)), ((359049/1000000),(159947/250000)), ((313969/500000),(873721/1000000)), ((138769/500000),(630207/1000000)), ((101761/125000),1), ((31037/250000),(487269/1000000)), ((143159/1000000),(93721/200000)), ((750613/1000000),1)]
def cutGroup6 : List Cut := [⟨0,4,true,(534999/1000000)⟩, ⟨0,12,false,(93721/200000)⟩, ⟨1,2,true,(267587/500000)⟩, ⟨2,11,false,(487269/1000000)⟩, ⟨3,12,true,(143159/1000000)⟩, ⟨4,2,false,(873703/1000000)⟩, ⟨5,10,true,(101761/125000)⟩, ⟨6,4,false,(860467/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31037/250000),(9047/20000)), ((31157/250000),(91999/200000)), ((267587/500000),(873703/1000000)), ((265417/500000),(172101/200000)), ((534999/1000000),(860467/1000000)), ((285629/500000),(870349/1000000)), ((124631/1000000),(186293/500000)), ((22443/62500),(639753/1000000)), ((313969/500000),(873703/1000000)), ((138777/500000),(630207/1000000)), ((101761/125000),1), ((31037/250000),(487269/1000000)), ((143159/1000000),(93721/200000)), ((75067/100000),1)]
def cutGroup7 : List Cut := [⟨7,5,false,(870349/1000000)⟩, ⟨7,13,true,(75067/100000)⟩, ⟨8,6,true,(124631/1000000)⟩, ⟨9,7,false,(639753/1000000)⟩, ⟨10,8,false,(873703/1000000)⟩, ⟨11,9,true,(138777/500000)⟩, ⟨12,0,false,(9047/20000)⟩, ⟨12,7,true,(22443/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨13,9,false,(630113/1000000)⟩, ⟨14,6,false,(46563/125000)⟩, ⟨15,8,true,(628063/1000000)⟩, ⟨17,5,true,(571297/1000000)⟩, ⟨18,3,false,(860467/1000000)⟩, ⟨19,1,false,(459969/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  exact coordinate_bounds p hbox hs hstate41


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-65692254231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-114724049021/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-20812624709/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-25261615661/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((42132498137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13981114609/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-31698630459/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-15092683389/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-6502321729/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21173425937/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((57301690347/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-45964299707/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((69272256197/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht13 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨578, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation4
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation4
def factor4 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation5
def rel : Relation := Relation.quad (3,8,4,5) [7] true
end CoordinateRelation5
def factor5 : Polynomial := [(1,[2, 11]), (-1,[2]), (-1,[3, 4]), (-1,[11]), ((551/1000),[]), (1,[3, 10])]
namespace CoordinateRelation6
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
end CoordinateRelation6
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(1,[2]),(-1,[4])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1]), ((-31157/250000),[])]
def factor18 : Polynomial := [(1,[3]), ((-265417/500000),[])]
def factor19 : Polynomial := [(1,[0]), ((-31037/250000),[])]
def factor20 : Polynomial := [(1,[4]), ((-534999/1000000),[])]
def factor21 : Polynomial := [(-1,[1]), ((459969/1000000),[])]
def factor22 : Polynomial := [(-1,[5]), ((870349/1000000),[])]
def factor23 : Polynomial := [(1,[6]), ((-124631/1000000),[])]
def factor24 : Polynomial := [(-1,[9]), ((630113/1000000),[])]
def factor25 : Polynomial := [(1,[11]), ((-31037/250000),[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(-1,[12]), ((93721/200000),[])]
def factor28 : Polynomial := [(1,[2]), ((-267587/500000),[])]
def factor29 : Polynomial := [(-1,[2]), ((873703/1000000),[])]
def factor30 : Polynomial := [(-1,[3]), ((860467/1000000),[])]
def factor31 : Polynomial := [(-1,[8]), ((873703/1000000),[])]
def factor32 : Polynomial := [(-1,[10]), (1,[])]
def factor33 : Polynomial := [(-1,[4]), ((860467/1000000),[])]
def factor34 : Polynomial := [(1,[7]), ((-22443/62500),[])]
def factor35 : Polynomial := [(1,[12]), ((-143159/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35], [(2,[17, 18]), (58,[19, 20]), (62,[21, 22]), (11,[19, 23]), (2,[17, 24]), (1,[17, 25]), (62,[17, 26]), (69,[19, 27]), (19,[28, 22]), (20,[29, 25]), (17,[30, 31]), (19,[18, 32]), (9,[33, 34]), (14,[33, 24]), (5,[20, 25]), (60,[22, 23]), (23,[22, 35]), (7,[23, 26]), (5,[31, 25]), (5,[24, 32]), (1,[0]), (30,[1]), (38,[2, 17]), (40,[2, 29]), (49,[2, 20]), (7,[2, 27]), (4,[3]), (14,[4]), (5,[5]), (19,[6]), (10,[7]), (58,[8]), (69,[9]), (2,[10]), (100,[11]), (62,[12]), (19,[13]), (19,[14]), (40,[15]), (5,[16])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation6.terms (by
      have h := p.upper_area.2
      norm_num [CoordinateRelation6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (31157/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (265417/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (31037/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (534999/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (459969/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (870349/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (124631/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (630113/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31037/250000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (93721/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (267587/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (873703/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (860467/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (873703/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (860467/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (22443/62500) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (143159/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmpmmmmp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmmmpm
