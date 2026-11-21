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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppp

/-! The scalar contradiction of the BC/FS route Rmmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpppmpp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-180069959083/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((11248898009/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12672877301/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((8976958033/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-60092316423/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-52680786977/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((4031098259/171875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-234874899507/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((509096271/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-18283869281/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-44473960533/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((37419141037/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((38317129/500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb21 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨569, false, (65789190621/125000000000)⟩, ⟨156, false, (140959308063/250000000000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨359, false, (747511/1000000)⟩, ⟨135, false, (108909/125000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨127, false, (281546436477/500000000000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨35, false, (108909/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (2490809533/20000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨349, true, (3276897329/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨345, true, (16091/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (178281258481/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (50307466301/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (271878875637/500000000000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (65789190621/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((65789190621/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (140959308063/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((140959308063/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (464126171709/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((464126171709/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (6954752789/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((6954752789/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (747511/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((747511/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (108909/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((108909/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23312474523/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23312474523/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (34869/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((34869/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (281546436477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((281546436477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436003094217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436003094217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (163629410389/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((163629410389/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (747511/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747511/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (63283533749/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((63283533749/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (355021886597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((355021886597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (654708256861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((654708256861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (81839341323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((81839341323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (751447/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((751447/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (81839341323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((81839341323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (108909/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((108909/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (2490809533/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-2490809533/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66635443197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66635443197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (3276897329/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-3276897329/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (83248464751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-83248464751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (5545247211/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5545247211/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (16091/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-16091/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (178281258481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-178281258481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (50307466301/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-50307466301/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (271878875637/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-271878875637/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (36291370133/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-36291370133/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (87111425419/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-87111425419/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (20165726789/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-20165726789/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (-1,[346, 25]), (-1,[46, 235]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (1,[146, 235]), (-1,[136, 245]), (-1,[346, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 4 1 7 9
def clause : Clause := [[(1,[147, 569]), (-1,[179, 456]), (-1,[479, 156]), (-1,[149, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 4 5 7 9
def clause : Clause := [[(-1,[457, 189]), (-1,[579, 148]), (-1,[479, 158]), (1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (1,[145, 79]), (-1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,0,4,1,7⟩
def clause : Clause := [[(-1,[49, 179]), (-1,[19, 479]), (1,[79, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(1,[147, 59]), (-1,[179, 45]), (-1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (-1,[468, 25]), (1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 7 0 2 1 6
def clause : Clause := [[(-1,[12, 567]), (-1,[126, 57]), (1,[16, 257]), (-1,[26, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (3,2,0,6,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [[(-1,[247, 159]), (-1,[479, 125]), (1,[279, 145]), (-1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C92.terms (by
      have h := p.upper_area.1
      norm_num [C92.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C93.terms (by
      have h := p.upper_area.2
      norm_num [C93.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,6,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 69, 38], ⟨45, true, (15527/50000)⟩⟩, ⟨.polynomial 1, [17, 69, 32], ⟨17, false, (93743/200000)⟩⟩, ⟨.polynomial 2, [14, 63, 56], ⟨356, false, (561511/1000000)⟩⟩, ⟨.polynomial 3, [61, 57, 41], ⟨245, true, (15527/50000)⟩⟩, ⟨.polynomial 4, [80, 73, 79, 76, 22], ⟨36, true, (5621/50000)⟩⟩, ⟨.polynomial 5, [80, 47, 0, 49, 24], ⟨356, true, (168773/1000000)⟩⟩, ⟨.polynomial 6, [68, 52, 66, 54, 19], ⟨138, true, (53097/500000)⟩⟩, ⟨.polynomial 7, [83, 43, 6, 53, 13], ⟨48, true, (29963/250000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (29963/250000)⟩, ⟨138, true, (53097/500000)⟩, ⟨356, true, (168773/1000000)⟩, ⟨36, true, (5621/50000)⟩, ⟨245, true, (15527/50000)⟩, ⟨356, false, (561511/1000000)⟩, ⟨17, false, (93743/200000)⟩, ⟨45, true, (15527/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 44, 54, 47, 14], ⟨148, true, (18017/125000)⟩⟩, ⟨.polynomial 9, [84, 40, 77, 53, 25], ⟨357, true, (152961/1000000)⟩⟩, ⟨.polynomial 10, [84, 39, 76, 54, 26], ⟨139, true, (115353/1000000)⟩⟩, ⟨.polynomial 11, [70, 35, 63, 45, 19], ⟨149, true, (98447/1000000)⟩⟩, ⟨.polynomial 12, [60, 44, 54, 51, 17], ⟨146, true, (171837/1000000)⟩⟩, ⟨.polynomial 13, [61, 44, 57, 47, 16], ⟨137, true, (163257/1000000)⟩⟩, ⟨.polynomial 14, [59, 41, 55, 49, 18], ⟨469, true, (33139/250000)⟩⟩, ⟨.polynomial 15, [78, 87, 9, 98, 69, 91, 33], ⟨236, true, (23239/200000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (23239/200000)⟩, ⟨469, true, (33139/250000)⟩, ⟨137, true, (163257/1000000)⟩, ⟨146, true, (171837/1000000)⟩, ⟨149, true, (98447/1000000)⟩, ⟨139, true, (115353/1000000)⟩, ⟨357, true, (152961/1000000)⟩, ⟨148, true, (18017/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 88, 48, 99, 70, 89, 34], ⟨126, true, (75447/500000)⟩⟩, ⟨.polynomial 17, [71, 88, 44, 100, 70, 89, 35], ⟨269, true, (3511/25000)⟩⟩, ⟨.polynomial 18, [62, 90, 50, 94, 60, 17, 35], ⟨356, true, (212203/1000000)⟩⟩, ⟨.polynomial 18, [63, 91, 51, 95, 61, 18, 16], ⟨14, true, (141991/500000)⟩⟩, ⟨.polynomial 19, [96, 74, 67, 102, 92, 83, 30], ⟨36, true, (4751/40000)⟩⟩, ⟨.polynomial 20, [1, 75, 8, 103, 93, 76, 31], ⟨16, true, (64861/500000)⟩⟩, ⟨.polynomial 21, [94, 75, 7, 104, 93, 76, 32], ⟨69, true, (54339/500000)⟩⟩, ⟨.polynomial 22, [71, 77, 65, 19, 70, 78, 35], ⟨146, true, (86623/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (86623/500000)⟩, ⟨69, true, (54339/500000)⟩, ⟨16, true, (64861/500000)⟩, ⟨36, true, (4751/40000)⟩, ⟨14, true, (141991/500000)⟩, ⟨356, true, (212203/1000000)⟩, ⟨269, true, (3511/25000)⟩, ⟨126, true, (75447/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [61, 76, 49, 83, 57, 79, 26], ⟨127, true, (95443/500000)⟩⟩, ⟨.polynomial 24, [108, 67, 97, 87, 105, 73, 44], ⟨246, true, (125561/1000000)⟩⟩, ⟨.polynomial 25, [108, 68, 80, 100, 106, 70, 37], ⟨56, true, (140143/1000000)⟩⟩, ⟨.polynomial 26, [26, 69, 0, 75, 99, 71, 46], ⟨456, true, (214791/1000000)⟩⟩, ⟨.polynomial 27, [1, 21, 92, 72, 95, 70, 47], ⟨568, true, (34521/250000)⟩⟩, ⟨.polynomial 28, [3, 15, 80, 77, 86, 71, 40], ⟨467, true, (26799/200000)⟩⟩, ⟨.polynomial 29, [2, 19, 57, 78, 65, 72, 35], ⟨469, true, (100137/500000)⟩⟩, ⟨.polynomial 30, [101, 64, 62, 102, 99, 19, 33], ⟨17, true, (8221/62500)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (8221/62500)⟩, ⟨469, true, (100137/500000)⟩, ⟨467, true, (26799/200000)⟩, ⟨568, true, (34521/250000)⟩, ⟨456, true, (214791/1000000)⟩, ⟨56, true, (140143/1000000)⟩, ⟨246, true, (125561/1000000)⟩, ⟨127, true, (95443/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [64, 65, 60, 20, 63, 1, 34], ⟨167, true, (115761/1000000)⟩⟩, ⟨.polynomial 32, [57, 5, 66, 65, 21, 61, 33], ⟨147, true, (13081/125000)⟩⟩, ⟨.polynomial 33, [117, 65, 93, 102, 115, 71, 51], ⟨257, true, (11717/125000)⟩⟩, ⟨.polynomial 34, [72, 58, 60, 26, 68, 65, 37], ⟨178, true, (103421/1000000)⟩⟩, ⟨.polynomial 35, [35, 60, 106, 69, 16, 61, 39], ⟨79, true, (14601/100000)⟩⟩, ⟨.polynomial 36, [33, 61, 92, 70, 96, 62, 40], ⟨279, true, (195597/1000000)⟩⟩, ⟨.polynomial 37, [87, 62, 82, 71, 86, 63, 41], ⟨379, true, (92387/500000)⟩⟩, ⟨.polynomial 38, [111, 12, 11], ⟨45, true, (223967/500000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (223967/500000)⟩, ⟨379, true, (92387/500000)⟩, ⟨279, true, (195597/1000000)⟩, ⟨79, true, (14601/100000)⟩, ⟨178, true, (103421/1000000)⟩, ⟨257, true, (11717/125000)⟩, ⟨147, true, (13081/125000)⟩, ⟨167, true, (115761/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (223967/500000)⟩, ⟨379, true, (92387/500000)⟩, ⟨279, true, (195597/1000000)⟩, ⟨79, true, (14601/100000)⟩, ⟨178, true, (103421/1000000)⟩, ⟨257, true, (11717/125000)⟩, ⟨147, true, (13081/125000)⟩, ⟨167, true, (115761/1000000)⟩, ⟨17, true, (8221/62500)⟩, ⟨469, true, (100137/500000)⟩, ⟨467, true, (26799/200000)⟩, ⟨568, true, (34521/250000)⟩, ⟨456, true, (214791/1000000)⟩, ⟨56, true, (140143/1000000)⟩, ⟨246, true, (125561/1000000)⟩, ⟨127, true, (95443/500000)⟩, ⟨146, true, (86623/500000)⟩, ⟨69, true, (54339/500000)⟩, ⟨16, true, (64861/500000)⟩, ⟨36, true, (4751/40000)⟩, ⟨356, true, (212203/1000000)⟩, ⟨269, true, (3511/25000)⟩, ⟨126, true, (75447/500000)⟩, ⟨236, true, (23239/200000)⟩, ⟨139, true, (115353/1000000)⟩, ⟨357, true, (152961/1000000)⟩, ⟨148, true, (18017/125000)⟩, ⟨48, true, (29963/250000)⟩, ⟨138, true, (53097/500000)⟩, ⟨17, false, (93743/200000)⟩, ⟨156, false, (140959308063/250000000000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨135, false, (108909/125000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨35, false, (108909/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨345, true, (16091/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (50307466301/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (271878875637/500000000000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 29, 30, 31, 32, 33, 38, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 73, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 96, 99, 100, 104, 105, 106, 108, 112, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [80, 18, 16], ⟨14, true, (6187/15625)⟩⟩, ⟨.polynomial 40, [81, 78, 11], ⟨47, true, (63999/200000)⟩⟩, ⟨.polynomial 41, [82, 19, 11], ⟨49, true, (12561/31250)⟩⟩, ⟨.polynomial 42, [82, 11, 59], ⟨15, true, (9923/31250)⟩⟩, ⟨.polynomial 43, [17, 80, 15], ⟨58, true, (371227/1000000)⟩⟩, ⟨.polynomial 44, [84, 8, 57], ⟨59, true, (33201/100000)⟩⟩, ⟨.polynomial 45, [29, 78, 26], ⟨235, true, (210699/500000)⟩⟩, ⟨.polynomial 46, [21, 79, 19], ⟨245, true, (54169/125000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (54169/125000)⟩, ⟨235, true, (210699/500000)⟩, ⟨59, true, (33201/100000)⟩, ⟨58, true, (371227/1000000)⟩, ⟨15, true, (9923/31250)⟩, ⟨49, true, (12561/31250)⟩, ⟨47, true, (63999/200000)⟩, ⟨14, true, (6187/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [22, 78, 18], ⟨247, true, (88139/250000)⟩⟩, ⟨.polynomial 48, [14, 24, 65], ⟨125, true, (188811/500000)⟩⟩, ⟨.polynomial 49, [82, 79, 21], ⟨258, true, (81021/250000)⟩⟩, ⟨.polynomial 50, [16, 13, 63], ⟨259, true, (382333/1000000)⟩⟩, ⟨.polynomial 51, [81, 33, 61], ⟨289, true, (8161/25000)⟩⟩, ⟨.polynomial 52, [38, 14, 65], ⟨359, true, (86147/200000)⟩⟩, ⟨.polynomial 53, [73, 20, 70], ⟨145, true, (36331/125000)⟩⟩, ⟨.polynomial 54, [71, 69, 22], ⟨156, true, (301761/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (301761/1000000)⟩, ⟨145, true, (36331/125000)⟩, ⟨359, true, (86147/200000)⟩, ⟨289, true, (8161/25000)⟩, ⟨259, true, (382333/1000000)⟩, ⟨258, true, (81021/250000)⟩, ⟨125, true, (188811/500000)⟩, ⟨247, true, (88139/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [72, 69, 20], ⟨158, true, (289421/1000000)⟩⟩, ⟨.polynomial 56, [13, 47], ⟨16, true, (71261/500000)⟩⟩, ⟨.polynomial 57, [11, 55], ⟨234, true, (13717/100000)⟩⟩, ⟨.polynomial 58, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 59, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 41, 34, 40, 99, 45, 76], ⟨169, true, (19319/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 84, 4, 41, 49, 87, 48], ⟨468, true, (106091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 35, 36, 103, 105, 104], ⟨36, true, (4133/31250)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (4133/31250)⟩, ⟨468, true, (106091/1000000)⟩, ⟨169, true, (19319/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨234, true, (13717/100000)⟩, ⟨16, true, (71261/500000)⟩, ⟨158, true, (289421/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 36, 37, 104, 114, 5, 17], ⟨236, true, (146233/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [70, 37, 38, 105, 109, 98, 14], ⟨268, true, (62073/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [71, 38, 39, 106, 69, 58], ⟨156, false, (546499/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [70, 83, 35, 106, 74, 73], ⟨37, false, (2867/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [71, 84, 36, 107, 70, 106], ⟨79, false, (911/2000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 85, 37, 108, 115, 101, 51], ⟨267, true, (101223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 86, 38, 109, 112, 98, 97], ⟨347, true, (49103/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [74, 87, 39, 110, 31, 16], ⟨457, true, (104913/1000000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (104913/1000000)⟩, ⟨347, true, (49103/250000)⟩, ⟨267, true, (101223/1000000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨156, false, (546499/1000000)⟩, ⟨268, true, (62073/500000)⟩, ⟨236, true, (146233/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [75, 88, 40, 111, 27, 15], ⟨578, true, (46921/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [71, 95, 55, 8, 13, 12], ⟨26, false, (10681/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [72, 96, 56, 9, 108, 101], ⟨146, true, (86877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 97, 57, 10, 26, 4, 41], ⟨467, true, (40257/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 98, 58, 11, 25, 99, 19], ⟨568, true, (169719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 99, 59, 12, 39, 38, 88], ⟨679, true, (25747/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 100, 60, 13, 25, 98, 88], ⟨689, true, (126169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 51, 111, 53, 126, 38, 35], ⟨16, true, (87347/500000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (87347/500000)⟩, ⟨689, true, (126169/1000000)⟩, ⟨679, true, (25747/200000)⟩, ⟨568, true, (169719/1000000)⟩, ⟨467, true, (40257/250000)⟩, ⟨146, true, (86877/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨578, true, (46921/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (87347/500000)⟩, ⟨689, true, (126169/1000000)⟩, ⟨679, true, (25747/200000)⟩, ⟨568, true, (169719/1000000)⟩, ⟨467, true, (40257/250000)⟩, ⟨146, true, (86877/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨578, true, (46921/500000)⟩, ⟨457, true, (104913/1000000)⟩, ⟨267, true, (101223/1000000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨156, false, (546499/1000000)⟩, ⟨268, true, (62073/500000)⟩, ⟨236, true, (146233/1000000)⟩, ⟨36, true, (4133/31250)⟩, ⟨468, true, (106091/1000000)⟩, ⟨169, true, (19319/200000)⟩, ⟨234, true, (13717/100000)⟩, ⟨158, true, (289421/1000000)⟩, ⟨156, true, (301761/1000000)⟩, ⟨359, true, (86147/200000)⟩, ⟨259, true, (382333/1000000)⟩, ⟨125, true, (188811/500000)⟩, ⟨245, true, (54169/125000)⟩, ⟨59, true, (33201/100000)⟩, ⟨15, true, (9923/31250)⟩, ⟨49, true, (12561/31250)⟩, ⟨47, true, (63999/200000)⟩, ⟨14, true, (6187/15625)⟩, ⟨45, true, (223967/500000)⟩, ⟨379, true, (92387/500000)⟩, ⟨257, true, (11717/125000)⟩, ⟨147, true, (13081/125000)⟩, ⟨469, true, (100137/500000)⟩, ⟨456, true, (214791/1000000)⟩, ⟨56, true, (140143/1000000)⟩, ⟨246, true, (125561/1000000)⟩, ⟨356, true, (212203/1000000)⟩, ⟨269, true, (3511/25000)⟩, ⟨126, true, (75447/500000)⟩, ⟨139, true, (115353/1000000)⟩, ⟨148, true, (18017/125000)⟩, ⟨138, true, (53097/500000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨135, false, (108909/125000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨35, false, (108909/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (50307466301/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 26, 28, 30, 32, 34, 36, 37, 38, 39, 40, 41, 45, 46, 49, 52, 53, 54, 60, 61, 62, 64, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [51, 35, 79, 37, 89, 28, 84], ⟨67, true, (61797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [52, 36, 80, 38, 88, 28, 26], ⟨69, true, (89067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 7, 42, 39, 83, 77, 45], ⟨368, true, (94899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [48, 68, 72, 11, 96, 95, 90], ⟨27, true, (61483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [49, 69, 73, 12, 33, 30, 87], ⟨17, true, (198699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [50, 70, 74, 13, 85, 28, 83], ⟨127, true, (1161/5000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [51, 71, 75, 14, 83, 80, 47], ⟨137, true, (264833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [52, 72, 76, 15, 12, 27, 24], ⟨167, true, (76583/500000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (76583/500000)⟩, ⟨137, true, (264833/1000000)⟩, ⟨127, true, (1161/5000)⟩, ⟨17, true, (198699/1000000)⟩, ⟨27, true, (61483/500000)⟩, ⟨368, true, (94899/1000000)⟩, ⟨69, true, (89067/500000)⟩, ⟨67, true, (61797/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [53, 73, 77, 16, 50, 27, 71], ⟨178, true, (35651/250000)⟩⟩, ⟨.polynomial 60, [24, 9, 81], ⟨13, true, (7999/20000)⟩⟩, ⟨.polynomial 61, [95, 10, 15], ⟨14, true, (55181/125000)⟩⟩, ⟨.polynomial 62, [96, 9, 45], ⟨49, true, (29463/62500)⟩⟩, ⟨.polynomial 1, [96, 7, 80], ⟨15, true, (384699/1000000)⟩⟩, ⟨.polynomial 63, [49, 95, 16], ⟨58, true, (201431/500000)⟩⟩, ⟨.polynomial 64, [96, 12, 15], ⟨89, true, (397303/1000000)⟩⟩, ⟨.polynomial 2, [29, 94, 53], ⟨235, true, (112859/250000)⟩⟩]
def state11 : List Endpoint := [⟨235, true, (112859/250000)⟩, ⟨89, true, (397303/1000000)⟩, ⟨58, true, (201431/500000)⟩, ⟨15, true, (384699/1000000)⟩, ⟨49, true, (29463/62500)⟩, ⟨14, true, (55181/125000)⟩, ⟨13, true, (7999/20000)⟩, ⟨178, true, (35651/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [30, 56, 88], ⟨123, true, (390127/1000000)⟩⟩, ⟨.polynomial 66, [31, 56, 88], ⟨239, true, (379673/1000000)⟩⟩, ⟨.polynomial 67, [55, 27, 22], ⟨247, true, (96953/250000)⟩⟩, ⟨.polynomial 68, [51, 13, 87], ⟨125, true, (52367/125000)⟩⟩, ⟨.polynomial 69, [99, 33, 23], ⟨258, true, (77373/200000)⟩⟩, ⟨.polynomial 70, [29, 54, 89], ⟨145, true, (302561/1000000)⟩⟩, ⟨.polynomial 71, [30, 91, 87], ⟨459, true, (290913/1000000)⟩⟩, ⟨.polynomial 72, [91, 89, 15], ⟨156, true, (169583/500000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (169583/500000)⟩, ⟨459, true, (290913/1000000)⟩, ⟨145, true, (302561/1000000)⟩, ⟨258, true, (77373/200000)⟩, ⟨125, true, (52367/125000)⟩, ⟨247, true, (96953/250000)⟩, ⟨239, true, (379673/1000000)⟩, ⟨123, true, (390127/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [92, 31, 15], ⟨158, true, (164723/500000)⟩⟩, ⟨.polynomial 74, [91, 90, 27], ⟨569, true, (62947/200000)⟩⟩, ⟨.polynomial 6, [9, 101, 107, 103, 80], ⟨138, true, (4901/40000)⟩⟩, ⟨.polynomial 75, [108, 48, 9, 100, 80], ⟨389, true, (4033/40000)⟩⟩, ⟨.polynomial 7, [114, 98, 58, 103, 76], ⟨48, true, (147257/1000000)⟩⟩, ⟨.polynomial 76, [47, 99, 53, 104, 77], ⟨248, true, (56899/500000)⟩⟩, ⟨.polynomial 8, [107, 100, 105, 8, 78], ⟨148, true, (37209/250000)⟩⟩, ⟨.polynomial 77, [61, 99, 115, 9, 88], ⟨457, true, (21321/200000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (21321/200000)⟩, ⟨148, true, (37209/250000)⟩, ⟨248, true, (56899/500000)⟩, ⟨48, true, (147257/1000000)⟩, ⟨389, true, (4033/40000)⟩, ⟨138, true, (4901/40000)⟩, ⟨569, true, (62947/200000)⟩, ⟨158, true, (164723/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨457, true, (21321/200000)⟩, ⟨148, true, (37209/250000)⟩, ⟨248, true, (56899/500000)⟩, ⟨48, true, (147257/1000000)⟩, ⟨389, true, (4033/40000)⟩, ⟨138, true, (4901/40000)⟩, ⟨569, true, (62947/200000)⟩, ⟨158, true, (164723/500000)⟩, ⟨156, true, (169583/500000)⟩, ⟨459, true, (290913/1000000)⟩, ⟨145, true, (302561/1000000)⟩, ⟨258, true, (77373/200000)⟩, ⟨125, true, (52367/125000)⟩, ⟨247, true, (96953/250000)⟩, ⟨123, true, (390127/1000000)⟩, ⟨235, true, (112859/250000)⟩, ⟨89, true, (397303/1000000)⟩, ⟨58, true, (201431/500000)⟩, ⟨15, true, (384699/1000000)⟩, ⟨49, true, (29463/62500)⟩, ⟨14, true, (55181/125000)⟩, ⟨13, true, (7999/20000)⟩, ⟨178, true, (35651/250000)⟩, ⟨137, true, (264833/1000000)⟩, ⟨127, true, (1161/5000)⟩, ⟨17, true, (198699/1000000)⟩, ⟨27, true, (61483/500000)⟩, ⟨368, true, (94899/1000000)⟩, ⟨69, true, (89067/500000)⟩, ⟨67, true, (61797/500000)⟩, ⟨16, true, (87347/500000)⟩, ⟨689, true, (126169/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨267, true, (101223/1000000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨156, false, (546499/1000000)⟩, ⟨268, true, (62073/500000)⟩, ⟨468, true, (106091/1000000)⟩, ⟨169, true, (19319/200000)⟩, ⟨259, true, (382333/1000000)⟩, ⟨245, true, (54169/125000)⟩, ⟨45, true, (223967/500000)⟩, ⟨379, true, (92387/500000)⟩, ⟨356, true, (212203/1000000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨135, false, (108909/125000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨35, false, (108909/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (50307466301/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 41, 42, 43, 44, 45, 48, 49, 54, 56, 62, 63, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [82, 7, 17, 68, 58], ⟨578, true, (104021/1000000)⟩⟩, ⟨.polynomial 10, [22, 68, 82, 74, 59], ⟨139, true, (66267/500000)⟩⟩, ⟨.polynomial 12, [78, 10, 73, 12, 50], ⟨146, true, (102493/500000)⟩⟩, ⟨.polynomial 79, [22, 67, 84, 72, 37], ⟨149, true, (23047/200000)⟩⟩, ⟨.polynomial 80, [85, 67, 20, 68, 38], ⟨189, true, (20021/200000)⟩⟩, ⟨.polynomial 15, [20, 88, 49, 95, 83, 89, 65], ⟨236, true, (149591/1000000)⟩⟩, ⟨.polynomial 16, [18, 89, 14, 96, 84, 26, 66], ⟨126, true, (195263/1000000)⟩⟩, ⟨.polynomial 17, [85, 26, 13, 97, 47, 90, 67], ⟨269, true, (11791/62500)⟩⟩]
def state14 : List Endpoint := [⟨269, true, (11791/62500)⟩, ⟨126, true, (195263/1000000)⟩, ⟨236, true, (149591/1000000)⟩, ⟨189, true, (20021/200000)⟩, ⟨149, true, (23047/200000)⟩, ⟨146, true, (102493/500000)⟩, ⟨139, true, (66267/500000)⟩, ⟨578, true, (104021/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [81, 91, 16, 92, 79, 50, 67], ⟨356, true, (63113/250000)⟩⟩, ⟨.polynomial 81, [80, 28, 48, 93, 7, 92, 68], ⟨369, true, (22413/200000)⟩⟩, ⟨.polynomial 82, [74, 52, 79, 28, 6, 92, 67], ⟨147, true, (67321/500000)⟩⟩, ⟨.polynomial 19, [95, 89, 86, 100, 94, 26, 63], ⟨36, true, (142017/1000000)⟩⟩, ⟨.polynomial 83, [95, 23, 50, 101, 15, 90, 64], ⟨68, true, (49389/500000)⟩⟩, ⟨.polynomial 84, [84, 24, 40, 25, 18, 91, 67], ⟨168, true, (116559/1000000)⟩⟩, ⟨.polynomial 24, [104, 85, 97, 28, 101, 90, 75], ⟨246, true, (70673/500000)⟩⟩, ⟨.polynomial 25, [104, 86, 93, 36, 102, 88, 68], ⟨56, true, (157329/1000000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (157329/1000000)⟩, ⟨246, true, (70673/500000)⟩, ⟨168, true, (116559/1000000)⟩, ⟨68, true, (49389/500000)⟩, ⟨36, true, (142017/1000000)⟩, ⟨147, true, (67321/500000)⟩, ⟨369, true, (22413/200000)⟩, ⟨356, true, (63113/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [58, 87, 0, 92, 99, 89, 77], ⟨456, true, (3843/15625)⟩⟩, ⟨.polynomial 28, [2, 40, 50, 93, 30, 88, 70], ⟨467, true, (90451/500000)⟩⟩, ⟨.polynomial 85, [96, 23, 55, 91, 29, 89, 71], ⟨568, true, (173491/1000000)⟩⟩, ⟨.polynomial 29, [2, 17, 25, 95, 28, 90, 67], ⟨469, true, (57179/250000)⟩⟩, ⟨.polynomial 86, [108, 86, 13, 102, 107, 88, 76], ⟨257, true, (49937/500000)⟩⟩, ⟨.polynomial 35, [63, 85, 39, 90, 41, 86, 68], ⟨79, true, (42593/200000)⟩⟩, ⟨.polynomial 36, [63, 86, 34, 91, 101, 87, 69], ⟨279, true, (226551/1000000)⟩⟩, ⟨.polynomial 87, [11, 7, 14], ⟨35, true, (275899/500000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (275899/500000)⟩, ⟨279, true, (226551/1000000)⟩, ⟨79, true, (42593/200000)⟩, ⟨257, true, (49937/500000)⟩, ⟨469, true, (57179/250000)⟩, ⟨568, true, (173491/1000000)⟩, ⟨467, true, (90451/500000)⟩, ⟨456, true, (3843/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [107, 8, 7], ⟨45, true, (496281/1000000)⟩⟩, ⟨.polynomial 39, [108, 55, 22], ⟨14, true, (11817/25000)⟩⟩, ⟨.polynomial 40, [109, 55, 8], ⟨47, true, (49687/125000)⟩⟩, ⟨.polynomial 41, [110, 55, 7], ⟨49, true, (9997/20000)⟩⟩, ⟨.polynomial 43, [12, 15, 9], ⟨58, true, (214799/500000)⟩⟩, ⟨.polynomial 44, [111, 7, 94], ⟨59, true, (79793/200000)⟩⟩, ⟨.polynomial 45, [24, 108, 21], ⟨235, true, (495043/1000000)⟩⟩, ⟨.polynomial 46, [16, 109, 14], ⟨245, true, (240149/500000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (240149/500000)⟩, ⟨235, true, (495043/1000000)⟩, ⟨59, true, (79793/200000)⟩, ⟨58, true, (214799/500000)⟩, ⟨49, true, (9997/20000)⟩, ⟨47, true, (49687/125000)⟩, ⟨14, true, (11817/25000)⟩, ⟨45, true, (496281/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [17, 25, 29], ⟨124, true, (108319/200000)⟩⟩, ⟨.polynomial 47, [18, 66, 15], ⟨247, true, (423471/1000000)⟩⟩, ⟨.polynomial 89, [19, 26, 14], ⟨249, true, (279359/500000)⟩⟩, ⟨.polynomial 48, [14, 59, 103], ⟨125, true, (212537/500000)⟩⟩, ⟨.polynomial 49, [114, 73, 17], ⟨258, true, (390637/1000000)⟩⟩, ⟨.polynomial 50, [16, 14, 102], ⟨259, true, (16777/40000)⟩⟩, ⟨.polynomial 90, [31, 75, 24], ⟨128, true, (6812/15625)⟩⟩, ⟨.polynomial 51, [76, 31, 70], ⟨289, true, (438971/1000000)⟩⟩]
def state18 : List Endpoint := [⟨289, true, (438971/1000000)⟩, ⟨128, true, (6812/15625)⟩, ⟨259, true, (16777/40000)⟩, ⟨258, true, (390637/1000000)⟩, ⟨125, true, (212537/500000)⟩, ⟨249, true, (279359/500000)⟩, ⟨247, true, (423471/1000000)⟩, ⟨124, true, (108319/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨289, true, (438971/1000000)⟩, ⟨128, true, (6812/15625)⟩, ⟨259, true, (16777/40000)⟩, ⟨258, true, (390637/1000000)⟩, ⟨125, true, (212537/500000)⟩, ⟨249, true, (279359/500000)⟩, ⟨247, true, (423471/1000000)⟩, ⟨124, true, (108319/200000)⟩, ⟨245, true, (240149/500000)⟩, ⟨235, true, (495043/1000000)⟩, ⟨59, true, (79793/200000)⟩, ⟨58, true, (214799/500000)⟩, ⟨49, true, (9997/20000)⟩, ⟨47, true, (49687/125000)⟩, ⟨14, true, (11817/25000)⟩, ⟨45, true, (496281/1000000)⟩, ⟨35, true, (275899/500000)⟩, ⟨279, true, (226551/1000000)⟩, ⟨257, true, (49937/500000)⟩, ⟨469, true, (57179/250000)⟩, ⟨456, true, (3843/15625)⟩, ⟨56, true, (157329/1000000)⟩, ⟨246, true, (70673/500000)⟩, ⟨168, true, (116559/1000000)⟩, ⟨68, true, (49389/500000)⟩, ⟨36, true, (142017/1000000)⟩, ⟨147, true, (67321/500000)⟩, ⟨369, true, (22413/200000)⟩, ⟨356, true, (63113/250000)⟩, ⟨126, true, (195263/1000000)⟩, ⟨189, true, (20021/200000)⟩, ⟨146, true, (102493/500000)⟩, ⟨139, true, (66267/500000)⟩, ⟨578, true, (104021/1000000)⟩, ⟨457, true, (21321/200000)⟩, ⟨148, true, (37209/250000)⟩, ⟨248, true, (56899/500000)⟩, ⟨48, true, (147257/1000000)⟩, ⟨389, true, (4033/40000)⟩, ⟨138, true, (4901/40000)⟩, ⟨156, true, (169583/500000)⟩, ⟨15, true, (384699/1000000)⟩, ⟨178, true, (35651/250000)⟩, ⟨17, true, (198699/1000000)⟩, ⟨27, true, (61483/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨156, false, (546499/1000000)⟩, ⟨379, true, (92387/500000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨35, false, (108909/125000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 58, 62, 65, 66, 72, 74, 75, 76, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [34, 26, 71], ⟨145, true, (334247/1000000)⟩⟩, ⟨.polynomial 55, [72, 34, 43], ⟨158, true, (2717/8000)⟩⟩, ⟨.polynomial 56, [43, 50], ⟨16, true, (44797/250000)⟩⟩, ⟨.polynomial 57, [12, 59], ⟨234, true, (161143/1000000)⟩⟩, ⟨.polynomial 91, [12, 62], ⟨345, true, (129341/1000000)⟩⟩, ⟨.polynomial 92, [4], ⟨134, false, (665753/1000000)⟩⟩, ⟨.polynomial 93, [1], ⟨135, false, (870659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 35, 28, 32, 90, 39, 77], ⟨169, true, (50069/500000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (50069/500000)⟩, ⟨135, false, (870659/1000000)⟩, ⟨134, false, (665753/1000000)⟩, ⟨345, true, (129341/1000000)⟩, ⟨234, true, (161143/1000000)⟩, ⟨16, true, (44797/250000)⟩, ⟨158, true, (2717/8000)⟩, ⟨145, true, (334247/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 82, 5, 33, 45, 85, 43], ⟨468, true, (56409/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 29, 30, 94, 102, 5, 18], ⟨236, true, (6509/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [73, 41, 7, 95, 98, 46, 11], ⟨268, true, (28081/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 82, 54, 95, 100, 92, 40], ⟨267, true, (53763/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 83, 55, 96, 98, 7, 91], ⟨347, true, (196851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [75, 84, 56, 97, 29, 89], ⟨357, true, (154103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [76, 85, 57, 98, 29, 13], ⟨457, true, (117973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 86, 58, 99, 26, 13], ⟨578, true, (21853/200000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (21853/200000)⟩, ⟨457, true, (117973/1000000)⟩, ⟨357, true, (154103/1000000)⟩, ⟨347, true, (196851/1000000)⟩, ⟨267, true, (53763/500000)⟩, ⟨268, true, (28081/200000)⟩, ⟨236, true, (6509/40000)⟩, ⟨468, true, (56409/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [73, 90, 45, 6, 23, 95], ⟨146, true, (2093/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 91, 46, 7, 23, 4, 43], ⟨467, true, (607/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [75, 92, 47, 8, 21, 93, 16], ⟨568, true, (98303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 93, 48, 9, 36, 68, 86], ⟨679, true, (27871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 94, 49, 10, 20, 58, 50], ⟨689, true, (148469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [77, 41, 102, 43, 111, 35, 62], ⟨16, true, (25491/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [78, 42, 103, 44, 66, 35, 106], ⟨67, true, (72361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [79, 43, 104, 45, 110, 35, 33], ⟨69, true, (210513/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (210513/1000000)⟩, ⟨67, true, (72361/500000)⟩, ⟨16, true, (25491/125000)⟩, ⟨689, true, (148469/1000000)⟩, ⟨679, true, (27871/200000)⟩, ⟨568, true, (98303/500000)⟩, ⟨467, true, (607/3125)⟩, ⟨146, true, (2093/10000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [80, 44, 105, 46, 82, 19], ⟨356, false, (2381/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 8, 54, 47, 107, 102, 64], ⟨368, true, (19557/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [78, 97, 52, 11, 118, 117, 116], ⟨27, true, (31019/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [78, 95, 99, 12, 41, 68, 110], ⟨17, true, (28441/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [79, 96, 100, 13, 35, 32, 108], ⟨127, true, (249427/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [80, 97, 101, 14, 108, 105, 61], ⟨137, true, (275129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [81, 98, 102, 15, 13, 70, 22], ⟨167, true, (169907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [82, 99, 103, 16, 66, 29, 61], ⟨178, true, (157863/1000000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (157863/1000000)⟩, ⟨167, true, (169907/1000000)⟩, ⟨137, true, (275129/1000000)⟩, ⟨127, true, (249427/1000000)⟩, ⟨17, true, (28441/125000)⟩, ⟨27, true, (31019/250000)⟩, ⟨368, true, (19557/200000)⟩, ⟨356, false, (2381/5000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨178, true, (157863/1000000)⟩, ⟨167, true, (169907/1000000)⟩, ⟨137, true, (275129/1000000)⟩, ⟨127, true, (249427/1000000)⟩, ⟨17, true, (28441/125000)⟩, ⟨27, true, (31019/250000)⟩, ⟨368, true, (19557/200000)⟩, ⟨356, false, (2381/5000)⟩, ⟨69, true, (210513/1000000)⟩, ⟨67, true, (72361/500000)⟩, ⟨16, true, (25491/125000)⟩, ⟨689, true, (148469/1000000)⟩, ⟨679, true, (27871/200000)⟩, ⟨568, true, (98303/500000)⟩, ⟨467, true, (607/3125)⟩, ⟨146, true, (2093/10000)⟩, ⟨578, true, (21853/200000)⟩, ⟨457, true, (117973/1000000)⟩, ⟨357, true, (154103/1000000)⟩, ⟨267, true, (53763/500000)⟩, ⟨268, true, (28081/200000)⟩, ⟨236, true, (6509/40000)⟩, ⟨468, true, (56409/500000)⟩, ⟨169, true, (50069/500000)⟩, ⟨135, false, (870659/1000000)⟩, ⟨134, false, (665753/1000000)⟩, ⟨345, true, (129341/1000000)⟩, ⟨234, true, (161143/1000000)⟩, ⟨259, true, (16777/40000)⟩, ⟨249, true, (279359/500000)⟩, ⟨245, true, (240149/500000)⟩, ⟨45, true, (496281/1000000)⟩, ⟨257, true, (49937/500000)⟩, ⟨469, true, (57179/250000)⟩, ⟨56, true, (157329/1000000)⟩, ⟨246, true, (70673/500000)⟩, ⟨168, true, (116559/1000000)⟩, ⟨68, true, (49389/500000)⟩, ⟨36, true, (142017/1000000)⟩, ⟨147, true, (67321/500000)⟩, ⟨369, true, (22413/200000)⟩, ⟨356, true, (63113/250000)⟩, ⟨126, true, (195263/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨379, true, (92387/500000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 37, 40, 47, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [38, 10, 70], ⟨13, true, (87789/200000)⟩⟩, ⟨.polynomial 61, [81, 11, 16], ⟨14, true, (126557/250000)⟩⟩, ⟨.polynomial 94, [82, 11, 16], ⟨47, true, (215981/500000)⟩⟩, ⟨.polynomial 62, [83, 11, 36], ⟨49, true, (532229/1000000)⟩⟩, ⟨.polynomial 1, [83, 8, 71], ⟨15, true, (51691/125000)⟩⟩, ⟨.polynomial 63, [39, 42, 18], ⟨58, true, (452713/1000000)⟩⟩, ⟨.polynomial 95, [16, 43, 42], ⟨18, true, (83853/200000)⟩⟩, ⟨.polynomial 2, [28, 83, 48], ⟨235, true, (508177/1000000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (508177/1000000)⟩, ⟨18, true, (83853/200000)⟩, ⟨58, true, (452713/1000000)⟩, ⟨15, true, (51691/125000)⟩, ⟨49, true, (532229/1000000)⟩, ⟨47, true, (215981/500000)⟩, ⟨14, true, (126557/250000)⟩, ⟨13, true, (87789/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [29, 50, 78], ⟨123, true, (112747/250000)⟩⟩, ⟨.polynomial 96, [44, 51, 24], ⟨124, true, (545909/1000000)⟩⟩, ⟨.polynomial 67, [45, 29, 24], ⟨247, true, (55389/125000)⟩⟩, ⟨.polynomial 68, [43, 14, 78], ⟨125, true, (442301/1000000)⟩⟩, ⟨.polynomial 69, [88, 32, 25], ⟨258, true, (430011/1000000)⟩⟩, ⟨.polynomial 97, [31, 59, 77], ⟨359, true, (431877/1000000)⟩⟩, ⟨.polynomial 70, [31, 53, 81], ⟨145, true, (69123/200000)⟩⟩, ⟨.polynomial 72, [82, 80, 16], ⟨156, true, (355907/1000000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (355907/1000000)⟩, ⟨145, true, (69123/200000)⟩, ⟨359, true, (431877/1000000)⟩, ⟨258, true, (430011/1000000)⟩, ⟨125, true, (442301/1000000)⟩, ⟨247, true, (55389/125000)⟩, ⟨124, true, (545909/1000000)⟩, ⟨123, true, (112747/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [83, 32, 16], ⟨158, true, (5627/15625)⟩⟩, ⟨.polynomial 74, [82, 81, 29], ⟨569, true, (65071/200000)⟩⟩, ⟨.polynomial 6, [9, 90, 95, 92, 74], ⟨138, true, (131469/1000000)⟩⟩, ⟨.polynomial 98, [45, 0, 91, 90, 44], ⟨358, true, (12501/125000)⟩⟩, ⟨.polynomial 99, [0, 60, 6, 26, 27], ⟨389, true, (56109/500000)⟩⟩, ⟨.polynomial 7, [102, 90, 52, 93, 71], ⟨48, true, (1569/10000)⟩⟩, ⟨.polynomial 76, [49, 91, 52, 94, 72], ⟨248, true, (15993/125000)⟩⟩, ⟨.polynomial 8, [97, 92, 95, 8, 73], ⟨148, true, (157423/1000000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (157423/1000000)⟩, ⟨248, true, (15993/125000)⟩, ⟨48, true, (1569/10000)⟩, ⟨389, true, (56109/500000)⟩, ⟨358, true, (12501/125000)⟩, ⟨138, true, (131469/1000000)⟩, ⟨569, true, (65071/200000)⟩, ⟨158, true, (5627/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 77, [55, 91, 103, 9, 83], ⟨457, true, (29897/250000)⟩⟩, ⟨.polynomial 78, [104, 8, 19, 92, 84], ⟨578, true, (115461/1000000)⟩⟩, ⟨.polynomial 100, [25, 89, 104, 28, 73], ⟨139, true, (70841/500000)⟩⟩, ⟨.polynomial 101, [20, 90, 105, 27, 74], ⟨189, true, (11451/100000)⟩⟩, ⟨.polynomial 12, [102, 12, 98, 13, 52], ⟨146, true, (218259/1000000)⟩⟩, ⟨.polynomial 79, [25, 92, 107, 97, 73], ⟨149, true, (127653/1000000)⟩⟩, ⟨.polynomial 15, [22, 110, 71, 117, 106, 111, 91], ⟨236, true, (166649/1000000)⟩⟩, ⟨.polynomial 16, [19, 111, 15, 118, 107, 29, 92], ⟨126, true, (105529/500000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (105529/500000)⟩, ⟨236, true, (166649/1000000)⟩, ⟨149, true, (127653/1000000)⟩, ⟨146, true, (218259/1000000)⟩, ⟨189, true, (11451/100000)⟩, ⟨139, true, (70841/500000)⟩, ⟨578, true, (115461/1000000)⟩, ⟨457, true, (29897/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 17, [108, 28, 14, 119, 60, 112, 93], ⟨269, true, (12771/62500)⟩⟩, ⟨.polynomial 18, [104, 113, 17, 114, 103, 64, 93], ⟨356, true, (33113/125000)⟩⟩, ⟨.polynomial 102, [104, 31, 35, 115, 36, 114, 94], ⟨367, true, (38289/250000)⟩⟩, ⟨.polynomial 81, [105, 31, 58, 116, 8, 115, 95], ⟨369, true, (122093/1000000)⟩⟩, ⟨.polynomial 82, [99, 67, 104, 31, 6, 115, 94], ⟨147, true, (147369/1000000)⟩⟩, ⟨.polynomial 19, [118, 113, 110, 123, 117, 29, 90], ⟨36, true, (4677/31250)⟩⟩, ⟨.polynomial 83, [118, 25, 60, 124, 16, 114, 91], ⟨68, true, (107591/1000000)⟩⟩, ⟨.polynomial 84, [109, 26, 45, 27, 20, 115, 94], ⟨168, true, (63857/500000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (63857/500000)⟩, ⟨68, true, (107591/1000000)⟩, ⟨36, true, (4677/31250)⟩, ⟨147, true, (147369/1000000)⟩, ⟨369, true, (122093/1000000)⟩, ⟨367, true, (38289/250000)⟩, ⟨356, true, (33113/125000)⟩, ⟨269, true, (12771/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨168, true, (63857/500000)⟩, ⟨68, true, (107591/1000000)⟩, ⟨36, true, (4677/31250)⟩, ⟨147, true, (147369/1000000)⟩, ⟨369, true, (122093/1000000)⟩, ⟨367, true, (38289/250000)⟩, ⟨356, true, (33113/125000)⟩, ⟨269, true, (12771/62500)⟩, ⟨126, true, (105529/500000)⟩, ⟨236, true, (166649/1000000)⟩, ⟨146, true, (218259/1000000)⟩, ⟨189, true, (11451/100000)⟩, ⟨139, true, (70841/500000)⟩, ⟨578, true, (115461/1000000)⟩, ⟨457, true, (29897/250000)⟩, ⟨148, true, (157423/1000000)⟩, ⟨248, true, (15993/125000)⟩, ⟨48, true, (1569/10000)⟩, ⟨389, true, (56109/500000)⟩, ⟨358, true, (12501/125000)⟩, ⟨138, true, (131469/1000000)⟩, ⟨156, true, (355907/1000000)⟩, ⟨258, true, (430011/1000000)⟩, ⟨125, true, (442301/1000000)⟩, ⟨247, true, (55389/125000)⟩, ⟨124, true, (545909/1000000)⟩, ⟨123, true, (112747/250000)⟩, ⟨58, true, (452713/1000000)⟩, ⟨15, true, (51691/125000)⟩, ⟨14, true, (126557/250000)⟩, ⟨13, true, (87789/200000)⟩, ⟨178, true, (157863/1000000)⟩, ⟨137, true, (275129/1000000)⟩, ⟨127, true, (249427/1000000)⟩, ⟨17, true, (28441/125000)⟩, ⟨27, true, (31019/250000)⟩, ⟨356, false, (2381/5000)⟩, ⟨69, true, (210513/1000000)⟩, ⟨67, true, (72361/500000)⟩, ⟨16, true, (25491/125000)⟩, ⟨689, true, (148469/1000000)⟩, ⟨568, true, (98303/500000)⟩, ⟨267, true, (53763/500000)⟩, ⟨268, true, (28081/200000)⟩, ⟨345, true, (129341/1000000)⟩, ⟨249, true, (279359/500000)⟩, ⟨245, true, (240149/500000)⟩, ⟨45, true, (496281/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨16, false, (355021886597/1000000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 29, 30, 31, 34, 35, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 59, 60, 66, 69, 70, 71, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [91, 74, 84, 26, 88, 78, 66], ⟨246, true, (149991/1000000)⟩⟩, ⟨.polynomial 25, [91, 75, 81, 31, 89, 76, 59], ⟨56, true, (16287/100000)⟩⟩, ⟨.polynomial 26, [49, 76, 0, 80, 86, 77, 68], ⟨456, true, (128287/500000)⟩⟩, ⟨.polynomial 28, [2, 35, 45, 81, 27, 77, 61], ⟨467, true, (198889/1000000)⟩⟩, ⟨.polynomial 103, [3, 16, 11, 82, 49, 78, 62], ⟨469, true, (250351/1000000)⟩⟩, ⟨.polynomial 86, [94, 74, 13, 88, 93, 76, 66], ⟨257, true, (104011/1000000)⟩⟩, ⟨.polynomial 104, [91, 77, 84, 89, 36, 20, 70], ⟨357, true, (160689/1000000)⟩⟩, ⟨.polynomial 35, [54, 74, 35, 79, 36, 75, 60], ⟨79, true, (236693/1000000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (236693/1000000)⟩, ⟨357, true, (160689/1000000)⟩, ⟨257, true, (104011/1000000)⟩, ⟨469, true, (250351/1000000)⟩, ⟨467, true, (198889/1000000)⟩, ⟨456, true, (128287/500000)⟩, ⟨56, true, (16287/100000)⟩, ⟨246, true, (149991/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 105, [81, 0, 35, 80, 25, 76, 73], ⟨789, true, (114067/1000000)⟩⟩, ⟨.polynomial 36, [55, 76, 32, 81, 34, 77, 62], ⟨279, true, (245463/1000000)⟩⟩, ⟨.polynomial 37, [54, 77, 85, 82, 88, 78, 63], ⟨379, true, (184877/1000000)⟩⟩, ⟨.polynomial 38, [95, 9, 8], ⟨45, true, (128111/250000)⟩⟩, ⟨.polynomial 39, [96, 51, 22], ⟨14, true, (515187/1000000)⟩⟩, ⟨.polynomial 40, [97, 51, 9], ⟨47, true, (436611/1000000)⟩⟩, ⟨.polynomial 41, [98, 51, 9], ⟨49, true, (69233/125000)⟩⟩, ⟨.polynomial 43, [13, 16, 56], ⟨58, true, (467067/1000000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (467067/1000000)⟩, ⟨49, true, (69233/125000)⟩, ⟨47, true, (436611/1000000)⟩, ⟨14, true, (515187/1000000)⟩, ⟨45, true, (128111/250000)⟩, ⟨379, true, (184877/1000000)⟩, ⟨279, true, (245463/1000000)⟩, ⟨789, true, (114067/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [99, 8, 84], ⟨59, true, (422693/1000000)⟩⟩, ⟨.polynomial 45, [26, 97, 23], ⟨235, true, (524553/1000000)⟩⟩, ⟨.polynomial 46, [17, 98, 15], ⟨245, true, (99913/200000)⟩⟩, ⟨.polynomial 88, [18, 27, 29], ⟨124, true, (144827/250000)⟩⟩, ⟨.polynomial 47, [19, 62, 16], ⟨247, true, (228203/500000)⟩⟩, ⟨.polynomial 89, [20, 28, 16], ⟨249, true, (302339/500000)⟩⟩, ⟨.polynomial 48, [16, 55, 93], ⟨125, true, (223219/500000)⟩⟩, ⟨.polynomial 50, [17, 13, 91], ⟨259, true, (221237/500000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (221237/500000)⟩, ⟨125, true, (223219/500000)⟩, ⟨249, true, (302339/500000)⟩, ⟨247, true, (228203/500000)⟩, ⟨124, true, (144827/250000)⟩, ⟨245, true, (99913/200000)⟩, ⟨235, true, (524553/1000000)⟩, ⟨59, true, (422693/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 90, [32, 67, 24], ⟨128, true, (479177/1000000)⟩⟩, ⟨.polynomial 51, [68, 32, 65], ⟨289, true, (49321/100000)⟩⟩, ⟨.polynomial 52, [19, 15, 94], ⟨359, true, (219283/500000)⟩⟩, ⟨.polynomial 53, [41, 30, 98], ⟨145, true, (359957/1000000)⟩⟩, ⟨.polynomial 55, [99, 41, 59], ⟨158, true, (91581/250000)⟩⟩, ⟨.polynomial 57, [11, 86], ⟨234, true, (42687/250000)⟩⟩, ⟨.polynomial 106, [27, 66], ⟨345, true, (6857/50000)⟩⟩, ⟨.polynomial 92, [3], ⟨134, false, (640043/1000000)⟩⟩]
def state31 : List Endpoint := [⟨134, false, (640043/1000000)⟩, ⟨345, true, (6857/50000)⟩, ⟨234, true, (42687/250000)⟩, ⟨158, true, (91581/250000)⟩, ⟨145, true, (359957/1000000)⟩, ⟨359, true, (219283/500000)⟩, ⟨289, true, (49321/100000)⟩, ⟨128, true, (479177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 93, [1], ⟨135, false, (43143/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [99, 107, 72, 35, 50, 109, 48], ⟨468, true, (116803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [84, 39, 72, 36, 116, 46, 101], ⟨169, true, (102829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [100, 32, 33, 119, 127, 5, 17], ⟨236, true, (169517/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [100, 46, 75, 120, 123, 52, 11], ⟨268, true, (37569/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [100, 108, 71, 120, 125, 117, 45], ⟨267, true, (109769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [101, 109, 72, 121, 123, 7, 116], ⟨347, true, (101217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [102, 110, 73, 122, 27, 11], ⟨457, true, (123921/1000000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (123921/1000000)⟩, ⟨347, true, (101217/500000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨268, true, (37569/250000)⟩, ⟨236, true, (169517/1000000)⟩, ⟨169, true, (102829/1000000)⟩, ⟨468, true, (116803/1000000)⟩, ⟨135, false, (43143/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨457, true, (123921/1000000)⟩, ⟨347, true, (101217/500000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨268, true, (37569/250000)⟩, ⟨236, true, (169517/1000000)⟩, ⟨169, true, (102829/1000000)⟩, ⟨468, true, (116803/1000000)⟩, ⟨135, false, (43143/50000)⟩, ⟨134, false, (640043/1000000)⟩, ⟨345, true, (6857/50000)⟩, ⟨234, true, (42687/250000)⟩, ⟨158, true, (91581/250000)⟩, ⟨359, true, (219283/500000)⟩, ⟨289, true, (49321/100000)⟩, ⟨259, true, (221237/500000)⟩, ⟨125, true, (223219/500000)⟩, ⟨249, true, (302339/500000)⟩, ⟨247, true, (228203/500000)⟩, ⟨124, true, (144827/250000)⟩, ⟨245, true, (99913/200000)⟩, ⟨59, true, (422693/1000000)⟩, ⟨58, true, (467067/1000000)⟩, ⟨49, true, (69233/125000)⟩, ⟨47, true, (436611/1000000)⟩, ⟨14, true, (515187/1000000)⟩, ⟨45, true, (128111/250000)⟩, ⟨379, true, (184877/1000000)⟩, ⟨279, true, (245463/1000000)⟩, ⟨789, true, (114067/1000000)⟩, ⟨357, true, (160689/1000000)⟩, ⟨257, true, (104011/1000000)⟩, ⟨469, true, (250351/1000000)⟩, ⟨456, true, (128287/500000)⟩, ⟨56, true, (16287/100000)⟩, ⟨246, true, (149991/1000000)⟩, ⟨68, true, (107591/1000000)⟩, ⟨36, true, (4677/31250)⟩, ⟨147, true, (147369/1000000)⟩, ⟨369, true, (122093/1000000)⟩, ⟨356, true, (33113/125000)⟩, ⟨126, true, (105529/500000)⟩, ⟨189, true, (11451/100000)⟩, ⟨139, true, (70841/500000)⟩, ⟨148, true, (157423/1000000)⟩, ⟨389, true, (56109/500000)⟩, ⟨358, true, (12501/125000)⟩, ⟨138, true, (131469/1000000)⟩, ⟨156, true, (355907/1000000)⟩, ⟨258, true, (430011/1000000)⟩, ⟨15, true, (51691/125000)⟩, ⟨17, true, (28441/125000)⟩, ⟨27, true, (31019/250000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 46, 48, 51, 52, 55, 58, 59, 60, 61, 62, 68, 74, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [66, 74, 50, 86, 21, 11], ⟨578, true, (5919/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [63, 78, 41, 5, 65, 9], ⟨346, false, (432629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [64, 79, 42, 6, 20, 83], ⟨146, true, (56341/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [65, 80, 43, 7, 20, 4, 40], ⟨467, true, (52259/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [66, 81, 44, 8, 52, 49, 15], ⟨568, true, (3373/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 82, 45, 9, 32, 31, 75], ⟨679, true, (14429/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 83, 46, 10, 19, 50, 47], ⟨689, true, (83473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 39, 90, 41, 99, 31, 56], ⟨16, true, (219579/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (219579/1000000)⟩, ⟨689, true, (83473/500000)⟩, ⟨679, true, (14429/100000)⟩, ⟨568, true, (3373/15625)⟩, ⟨467, true, (52259/250000)⟩, ⟨146, true, (56341/250000)⟩, ⟨346, false, (432629/1000000)⟩, ⟨578, true, (5919/50000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [69, 40, 91, 42, 59, 31, 94], ⟨67, true, (37717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 41, 92, 43, 98, 31, 29], ⟨69, true, (7087/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [71, 42, 93, 44, 73, 19], ⟨356, false, (465783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 8, 51, 45, 95, 90, 57], ⟨368, true, (3113/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [69, 86, 49, 12, 106, 105, 104], ⟨27, true, (62967/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [69, 84, 88, 13, 37, 62, 98], ⟨17, true, (120911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [70, 85, 89, 14, 32, 29, 96], ⟨127, true, (52253/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [71, 86, 90, 15, 96, 93, 57], ⟨137, true, (28061/100000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (28061/100000)⟩, ⟨127, true, (52253/200000)⟩, ⟨17, true, (120911/500000)⟩, ⟨27, true, (62967/500000)⟩, ⟨368, true, (3113/31250)⟩, ⟨356, false, (465783/1000000)⟩, ⟨69, true, (7087/31250)⟩, ⟨67, true, (37717/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [72, 87, 91, 16, 96, 55, 54], ⟨367, true, (79803/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [73, 88, 92, 17, 14, 64, 22], ⟨167, true, (178093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [74, 89, 93, 18, 61, 29, 59], ⟨178, true, (86783/500000)⟩⟩, ⟨.polynomial 60, [55, 11, 96], ⟨13, true, (462243/1000000)⟩⟩, ⟨.polynomial 61, [107, 12, 17], ⟨14, true, (537943/1000000)⟩⟩, ⟨.polynomial 94, [108, 12, 17], ⟨47, true, (56613/125000)⟩⟩, ⟨.polynomial 62, [109, 12, 53], ⟨49, true, (114027/200000)⟩⟩, ⟨.polynomial 1, [109, 9, 97], ⟨15, true, (213911/500000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (213911/500000)⟩, ⟨49, true, (114027/200000)⟩, ⟨47, true, (56613/125000)⟩, ⟨14, true, (537943/1000000)⟩, ⟨13, true, (462243/1000000)⟩, ⟨178, true, (86783/500000)⟩, ⟨167, true, (178093/1000000)⟩, ⟨367, true, (79803/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [57, 59, 19], ⟨58, true, (486333/1000000)⟩⟩, ⟨.polynomial 64, [60, 15, 18], ⟨89, true, (501321/1000000)⟩⟩, ⟨.polynomial 2, [30, 109, 65], ⟨235, true, (527421/1000000)⟩⟩, ⟨.polynomial 65, [31, 67, 104], ⟨123, true, (18943/40000)⟩⟩, ⟨.polynomial 96, [62, 68, 25], ⟨124, true, (586413/1000000)⟩⟩, ⟨.polynomial 68, [59, 14, 103], ⟨125, true, (114569/250000)⟩⟩, ⟨.polynomial 69, [113, 33, 25], ⟨258, true, (114787/250000)⟩⟩, ⟨.polynomial 107, [60, 15, 105], ⟨135, true, (534299/1000000)⟩⟩]
def state36 : List Endpoint := [⟨135, true, (534299/1000000)⟩, ⟨258, true, (114787/250000)⟩, ⟨125, true, (114569/250000)⟩, ⟨124, true, (586413/1000000)⟩, ⟨123, true, (18943/40000)⟩, ⟨235, true, (527421/1000000)⟩, ⟨89, true, (501321/1000000)⟩, ⟨58, true, (486333/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨135, true, (534299/1000000)⟩, ⟨258, true, (114787/250000)⟩, ⟨125, true, (114569/250000)⟩, ⟨124, true, (586413/1000000)⟩, ⟨123, true, (18943/40000)⟩, ⟨235, true, (527421/1000000)⟩, ⟨89, true, (501321/1000000)⟩, ⟨58, true, (486333/1000000)⟩, ⟨15, true, (213911/500000)⟩, ⟨49, true, (114027/200000)⟩, ⟨47, true, (56613/125000)⟩, ⟨14, true, (537943/1000000)⟩, ⟨13, true, (462243/1000000)⟩, ⟨178, true, (86783/500000)⟩, ⟨167, true, (178093/1000000)⟩, ⟨367, true, (79803/500000)⟩, ⟨137, true, (28061/100000)⟩, ⟨127, true, (52253/200000)⟩, ⟨17, true, (120911/500000)⟩, ⟨27, true, (62967/500000)⟩, ⟨368, true, (3113/31250)⟩, ⟨356, false, (465783/1000000)⟩, ⟨69, true, (7087/31250)⟩, ⟨67, true, (37717/250000)⟩, ⟨16, true, (219579/1000000)⟩, ⟨689, true, (83473/500000)⟩, ⟨679, true, (14429/100000)⟩, ⟨568, true, (3373/15625)⟩, ⟨467, true, (52259/250000)⟩, ⟨346, false, (432629/1000000)⟩, ⟨578, true, (5919/50000)⟩, ⟨457, true, (123921/1000000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨268, true, (37569/250000)⟩, ⟨169, true, (102829/1000000)⟩, ⟨468, true, (116803/1000000)⟩, ⟨135, false, (43143/50000)⟩, ⟨134, false, (640043/1000000)⟩, ⟨345, true, (6857/50000)⟩, ⟨234, true, (42687/250000)⟩, ⟨359, true, (219283/500000)⟩, ⟨259, true, (221237/500000)⟩, ⟨249, true, (302339/500000)⟩, ⟨245, true, (99913/200000)⟩, ⟨45, true, (128111/250000)⟩, ⟨789, true, (114067/1000000)⟩, ⟨147, true, (147369/1000000)⟩, ⟨369, true, (122093/1000000)⟩, ⟨356, true, (33113/125000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨345, false, (23312474523/50000000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨234, false, (63283533749/100000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 44, 46, 48, 51, 57, 60, 69, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [31, 46, 71], ⟨145, true, (36429/100000)⟩⟩, ⟨.polynomial 72, [72, 70, 15], ⟨156, true, (364093/1000000)⟩⟩, ⟨.polynomial 73, [73, 32, 15], ⟨158, true, (192473/500000)⟩⟩, ⟨.polynomial 74, [72, 71, 29], ⟨569, true, (33029/100000)⟩⟩, ⟨.polynomial 6, [8, 79, 84, 81, 65], ⟨138, true, (33697/250000)⟩⟩, ⟨.polynomial 98, [43, 0, 80, 5, 42], ⟨358, true, (21303/200000)⟩⟩, ⟨.polynomial 108, [6, 26, 0, 80, 27], ⟨138, true, (8471/62500)⟩⟩, ⟨.polynomial 99, [1, 54, 47, 27, 28], ⟨389, true, (24343/200000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (24343/200000)⟩, ⟨138, true, (8471/62500)⟩, ⟨358, true, (21303/200000)⟩, ⟨138, true, (33697/250000)⟩, ⟨569, true, (33029/100000)⟩, ⟨158, true, (192473/500000)⟩, ⟨156, true, (364093/1000000)⟩, ⟨145, true, (36429/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 7, [92, 81, 52, 83, 63], ⟨48, true, (40031/250000)⟩⟩, ⟨.polynomial 76, [48, 82, 52, 84, 64], ⟨248, true, (133703/1000000)⟩⟩, ⟨.polynomial 8, [87, 83, 85, 9, 65], ⟨148, true, (40287/250000)⟩⟩, ⟨.polynomial 77, [55, 82, 93, 10, 74], ⟨457, true, (124537/1000000)⟩⟩, ⟨.polynomial 78, [94, 9, 19, 83, 75], ⟨578, true, (61881/500000)⟩⟩, ⟨.polynomial 100, [25, 80, 94, 29, 65], ⟨139, true, (147393/1000000)⟩⟩, ⟨.polynomial 109, [25, 81, 95, 60, 66], ⟨149, true, (16997/125000)⟩⟩, ⟨.polynomial 12, [92, 13, 89, 14, 51], ⟨146, true, (226453/1000000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (226453/1000000)⟩, ⟨149, true, (16997/125000)⟩, ⟨139, true, (147393/1000000)⟩, ⟨578, true, (61881/500000)⟩, ⟨457, true, (124537/1000000)⟩, ⟨148, true, (40287/250000)⟩, ⟨248, true, (133703/1000000)⟩, ⟨48, true, (40031/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 80, [97, 61, 22, 83, 66], ⟨189, true, (31411/250000)⟩⟩, ⟨.polynomial 15, [22, 100, 65, 107, 96, 101, 82], ⟨236, true, (86077/500000)⟩⟩, ⟨.polynomial 16, [20, 101, 16, 108, 97, 29, 83], ⟨126, true, (219399/1000000)⟩⟩, ⟨.polynomial 17, [98, 28, 15, 109, 60, 102, 84], ⟨269, true, (42741/200000)⟩⟩, ⟨.polynomial 18, [20, 103, 18, 104, 94, 64, 84], ⟨356, true, (135109/500000)⟩⟩, ⟨.polynomial 81, [95, 30, 55, 105, 7, 104, 85], ⟨369, true, (128531/1000000)⟩⟩, ⟨.polynomial 82, [89, 66, 94, 30, 7, 104, 84], ⟨147, true, (76439/500000)⟩⟩, ⟨.polynomial 19, [107, 102, 99, 112, 106, 28, 81], ⟨36, true, (76129/500000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (76129/500000)⟩, ⟨147, true, (76439/500000)⟩, ⟨369, true, (128531/1000000)⟩, ⟨356, true, (135109/500000)⟩, ⟨269, true, (42741/200000)⟩, ⟨126, true, (219399/1000000)⟩, ⟨236, true, (86077/500000)⟩, ⟨189, true, (31411/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 83, [107, 25, 59, 113, 15, 103, 82], ⟨68, true, (112959/1000000)⟩⟩, ⟨.polynomial 84, [99, 26, 45, 27, 18, 104, 85], ⟨168, true, (135057/1000000)⟩⟩, ⟨.polynomial 24, [116, 100, 109, 30, 113, 103, 92], ⟨246, true, (383/2500)⟩⟩, ⟨.polynomial 25, [116, 101, 106, 39, 114, 27, 86], ⟨56, true, (166353/1000000)⟩⟩, ⟨.polynomial 26, [72, 102, 0, 105, 111, 28, 94], ⟨456, true, (261403/1000000)⟩⟩, ⟨.polynomial 103, [2, 15, 9, 106, 71, 103, 88], ⟨469, true, (265263/1000000)⟩⟩, ⟨.polynomial 33, [120, 101, 33, 112, 118, 18, 94], ⟨257, true, (107953/1000000)⟩⟩, ⟨.polynomial 104, [115, 102, 108, 113, 43, 19, 95], ⟨357, true, (167441/1000000)⟩⟩]
def state40 : List Endpoint := [⟨357, true, (167441/1000000)⟩, ⟨257, true, (107953/1000000)⟩, ⟨469, true, (265263/1000000)⟩, ⟨456, true, (261403/1000000)⟩, ⟨56, true, (166353/1000000)⟩, ⟨246, true, (383/2500)⟩, ⟨168, true, (135057/1000000)⟩, ⟨68, true, (112959/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [76, 99, 40, 104, 43, 100, 86], ⟨79, true, (49417/200000)⟩⟩, ⟨.polynomial 105, [106, 0, 40, 105, 24, 101, 98], ⟨789, true, (120433/1000000)⟩⟩, ⟨.polynomial 36, [77, 101, 36, 106, 37, 102, 88], ⟨279, true, (64531/250000)⟩⟩, ⟨.polynomial 37, [73, 102, 35, 107, 112, 103, 89], ⟨379, true, (11649/62500)⟩⟩, ⟨.polynomial 38, [119, 8, 7], ⟨45, true, (130189/250000)⟩⟩, ⟨.polynomial 39, [120, 61, 21], ⟨14, true, (67379/125000)⟩⟩, ⟨.polynomial 41, [121, 60, 8], ⟨49, true, (585047/1000000)⟩⟩, ⟨.polynomial 43, [11, 14, 66], ⟨58, true, (30949/62500)⟩⟩]
def state41 : List Endpoint := [⟨58, true, (30949/62500)⟩, ⟨49, true, (585047/1000000)⟩, ⟨14, true, (67379/125000)⟩, ⟨45, true, (130189/250000)⟩, ⟨379, true, (11649/62500)⟩, ⟨279, true, (64531/250000)⟩, ⟨789, true, (120433/1000000)⟩, ⟨79, true, (49417/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨58, true, (30949/62500)⟩, ⟨49, true, (585047/1000000)⟩, ⟨14, true, (67379/125000)⟩, ⟨45, true, (130189/250000)⟩, ⟨379, true, (11649/62500)⟩, ⟨279, true, (64531/250000)⟩, ⟨789, true, (120433/1000000)⟩, ⟨79, true, (49417/200000)⟩, ⟨357, true, (167441/1000000)⟩, ⟨257, true, (107953/1000000)⟩, ⟨469, true, (265263/1000000)⟩, ⟨456, true, (261403/1000000)⟩, ⟨56, true, (166353/1000000)⟩, ⟨246, true, (383/2500)⟩, ⟨168, true, (135057/1000000)⟩, ⟨68, true, (112959/1000000)⟩, ⟨36, true, (76129/500000)⟩, ⟨147, true, (76439/500000)⟩, ⟨369, true, (128531/1000000)⟩, ⟨356, true, (135109/500000)⟩, ⟨269, true, (42741/200000)⟩, ⟨126, true, (219399/1000000)⟩, ⟨236, true, (86077/500000)⟩, ⟨189, true, (31411/250000)⟩, ⟨146, true, (226453/1000000)⟩, ⟨139, true, (147393/1000000)⟩, ⟨578, true, (61881/500000)⟩, ⟨457, true, (124537/1000000)⟩, ⟨148, true, (40287/250000)⟩, ⟨248, true, (133703/1000000)⟩, ⟨48, true, (40031/250000)⟩, ⟨389, true, (24343/200000)⟩, ⟨138, true, (8471/62500)⟩, ⟨358, true, (21303/200000)⟩, ⟨156, true, (364093/1000000)⟩, ⟨258, true, (114787/250000)⟩, ⟨15, true, (213911/500000)⟩, ⟨47, true, (56613/125000)⟩, ⟨178, true, (86783/500000)⟩, ⟨367, true, (79803/500000)⟩, ⟨137, true, (28061/100000)⟩, ⟨127, true, (52253/200000)⟩, ⟨17, true, (120911/500000)⟩, ⟨27, true, (62967/500000)⟩, ⟨356, false, (465783/1000000)⟩, ⟨67, true, (37717/250000)⟩, ⟨16, true, (219579/1000000)⟩, ⟨689, true, (83473/500000)⟩, ⟨467, true, (52259/250000)⟩, ⟨346, false, (432629/1000000)⟩, ⟨267, true, (109769/1000000)⟩, ⟨268, true, (37569/250000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 41, 48, 50, 53, 55, 56, 57, 58, 59, 61, 63, 64, 65, 68, 69, 72, 73, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [83, 7, 69], ⟨59, true, (86617/200000)⟩⟩, ⟨.polynomial 45, [23, 81, 20], ⟨235, true, (133843/250000)⟩⟩, ⟨.polynomial 110, [63, 23, 77], ⟨236, false, (342119/1000000)⟩⟩, ⟨.polynomial 46, [16, 83, 14], ⟨245, true, (507603/1000000)⟩⟩, ⟨.polynomial 88, [17, 25, 28], ⟨124, true, (149763/250000)⟩⟩, ⟨.polynomial 47, [18, 55, 53], ⟨247, true, (94401/200000)⟩⟩, ⟨.polynomial 89, [19, 26, 16], ⟨249, true, (79021/125000)⟩⟩, ⟨.polynomial 48, [16, 48, 79], ⟨125, true, (231109/500000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (231109/500000)⟩, ⟨249, true, (79021/125000)⟩, ⟨247, true, (94401/200000)⟩, ⟨124, true, (149763/250000)⟩, ⟨245, true, (507603/1000000)⟩, ⟨236, false, (342119/1000000)⟩, ⟨235, true, (133843/250000)⟩, ⟨59, true, (86617/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [17, 13, 77], ⟨259, true, (459077/1000000)⟩⟩, ⟨.polynomial 90, [30, 60, 23], ⟨128, true, (126183/250000)⟩⟩, ⟨.polynomial 51, [61, 30, 57], ⟨289, true, (530927/1000000)⟩⟩, ⟨.polynomial 111, [19, 51, 83], ⟨135, true, (541051/1000000)⟩⟩, ⟨.polynomial 52, [20, 16, 81], ⟨359, true, (17873/40000)⟩⟩, ⟨.polynomial 53, [40, 30, 85], ⟨145, true, (74083/200000)⟩⟩, ⟨.polynomial 55, [86, 40, 52], ⟨158, true, (48791/125000)⟩⟩, ⟨.polynomial 112, [12, 64], ⟨234, false, (592827/1000000)⟩⟩]
def state43 : List Endpoint := [⟨234, false, (592827/1000000)⟩, ⟨158, true, (48791/125000)⟩, ⟨145, true, (74083/200000)⟩, ⟨359, true, (17873/40000)⟩, ⟨135, true, (541051/1000000)⟩, ⟨289, true, (530927/1000000)⟩, ⟨128, true, (126183/250000)⟩, ⟨259, true, (459077/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [14, 76], ⟨234, true, (17427/100000)⟩⟩, ⟨.polynomial 106, [28, 61], ⟨345, true, (142383/1000000)⟩⟩, ⟨.polynomial 92, [4], ⟨134, false, (125917/200000)⟩⟩, ⟨.polynomial 93, [7], ⟨345, false, (458949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 95, 66, 36, 50, 96, 48], ⟨468, true, (59191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [75, 60, 66, 37, 103, 46, 89], ⟨169, true, (104449/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [88, 33, 34, 106, 114, 5, 20], ⟨236, true, (172217/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [88, 47, 69, 107, 110, 52, 13], ⟨268, true, (3117/20000)⟩⟩]
def state44 : List Endpoint := [⟨268, true, (3117/20000)⟩, ⟨236, true, (172217/1000000)⟩, ⟨169, true, (104449/1000000)⟩, ⟨468, true, (59191/500000)⟩, ⟨345, false, (458949/1000000)⟩, ⟨134, false, (125917/200000)⟩, ⟨345, true, (142383/1000000)⟩, ⟨234, true, (17427/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 96, 66, 107, 112, 104, 45], ⟨267, true, (55477/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [89, 97, 67, 108, 110, 7, 103], ⟨347, true, (51547/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [90, 98, 68, 109, 29, 12], ⟨457, true, (126587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [91, 99, 69, 110, 27, 12], ⟨578, true, (125783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [89, 103, 49, 5, 12, 9], ⟨346, false, (413321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [90, 104, 50, 6, 24, 107], ⟨146, true, (233823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [91, 105, 51, 7, 24, 4, 47], ⟨467, true, (54023/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [92, 106, 52, 8, 66, 64, 16], ⟨568, true, (231297/1000000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (231297/1000000)⟩, ⟨467, true, (54023/250000)⟩, ⟨146, true, (233823/1000000)⟩, ⟨346, false, (413321/1000000)⟩, ⟨578, true, (125783/1000000)⟩, ⟨457, true, (126587/1000000)⟩, ⟨347, true, (51547/250000)⟩, ⟨267, true, (55477/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [93, 107, 53, 9, 37, 36, 100], ⟨679, true, (29553/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [94, 108, 54, 10, 22, 64, 56], ⟨689, true, (180893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [94, 45, 114, 47, 123, 36, 70], ⟨16, true, (227457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [95, 46, 115, 48, 78, 72, 118], ⟨67, true, (30797/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [96, 47, 116, 49, 122, 37, 35], ⟨69, true, (58707/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [97, 48, 117, 50, 99, 19], ⟨356, false, (577/1250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [97, 8, 59, 51, 119, 114, 70], ⟨368, true, (100473/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [96, 111, 56, 12, 130, 129, 128], ⟨27, true, (63369/500000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (63369/500000)⟩, ⟨368, true, (100473/1000000)⟩, ⟨356, false, (577/1250)⟩, ⟨69, true, (58707/250000)⟩, ⟨67, true, (30797/200000)⟩, ⟨16, true, (227457/1000000)⟩, ⟨689, true, (180893/1000000)⟩, ⟨679, true, (29553/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (63369/500000)⟩, ⟨368, true, (100473/1000000)⟩, ⟨356, false, (577/1250)⟩, ⟨69, true, (58707/250000)⟩, ⟨67, true, (30797/200000)⟩, ⟨16, true, (227457/1000000)⟩, ⟨689, true, (180893/1000000)⟩, ⟨679, true, (29553/200000)⟩, ⟨568, true, (231297/1000000)⟩, ⟨467, true, (54023/250000)⟩, ⟨146, true, (233823/1000000)⟩, ⟨346, false, (413321/1000000)⟩, ⟨578, true, (125783/1000000)⟩, ⟨457, true, (126587/1000000)⟩, ⟨267, true, (55477/500000)⟩, ⟨268, true, (3117/20000)⟩, ⟨236, true, (172217/1000000)⟩, ⟨169, true, (104449/1000000)⟩, ⟨468, true, (59191/500000)⟩, ⟨345, false, (458949/1000000)⟩, ⟨134, false, (125917/200000)⟩, ⟨345, true, (142383/1000000)⟩, ⟨234, true, (17427/100000)⟩, ⟨234, false, (592827/1000000)⟩, ⟨158, true, (48791/125000)⟩, ⟨359, true, (17873/40000)⟩, ⟨135, true, (541051/1000000)⟩, ⟨259, true, (459077/1000000)⟩, ⟨125, true, (231109/500000)⟩, ⟨249, true, (79021/125000)⟩, ⟨124, true, (149763/250000)⟩, ⟨245, true, (507603/1000000)⟩, ⟨14, true, (67379/125000)⟩, ⟨45, true, (130189/250000)⟩, ⟨789, true, (120433/1000000)⟩, ⟨357, true, (167441/1000000)⟩, ⟨257, true, (107953/1000000)⟩, ⟨469, true, (265263/1000000)⟩, ⟨56, true, (166353/1000000)⟩, ⟨246, true, (383/2500)⟩, ⟨68, true, (112959/1000000)⟩, ⟨36, true, (76129/500000)⟩, ⟨147, true, (76439/500000)⟩, ⟨369, true, (128531/1000000)⟩, ⟨356, true, (135109/500000)⟩, ⟨269, true, (42741/200000)⟩, ⟨126, true, (219399/1000000)⟩, ⟨189, true, (31411/250000)⟩, ⟨139, true, (147393/1000000)⟩, ⟨148, true, (40287/250000)⟩, ⟨358, true, (21303/200000)⟩, ⟨156, true, (364093/1000000)⟩, ⟨15, true, (213911/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 33, 35, 36, 42, 43, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 65, 68, 73, 74, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [57, 70, 74, 13, 32, 52, 83], ⟨17, true, (31183/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [58, 71, 75, 14, 31, 29, 81], ⟨127, true, (268383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [59, 72, 76, 15, 81, 28, 50], ⟨137, true, (285629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [60, 73, 77, 16, 81, 47, 46], ⟨367, true, (164529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [61, 74, 78, 17, 14, 55, 21], ⟨167, true, (182399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [62, 75, 79, 18, 54, 29, 52], ⟨178, true, (92897/500000)⟩⟩, ⟨.polynomial 60, [47, 11, 82], ⟨13, true, (94543/200000)⟩⟩, ⟨.polynomial 61, [92, 12, 17], ⟨14, true, (13857/25000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (13857/25000)⟩, ⟨13, true, (94543/200000)⟩, ⟨178, true, (92897/500000)⟩, ⟨167, true, (182399/1000000)⟩, ⟨367, true, (164529/1000000)⟩, ⟨137, true, (285629/1000000)⟩, ⟨127, true, (268383/1000000)⟩, ⟨17, true, (31183/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 94, [93, 12, 17], ⟨47, true, (463077/1000000)⟩⟩, ⟨.polynomial 62, [94, 12, 46], ⟨49, true, (593091/1000000)⟩⟩, ⟨.polynomial 1, [94, 9, 83], ⟨15, true, (54433/125000)⟩⟩, ⟨.polynomial 63, [49, 51, 19], ⟨58, true, (510609/1000000)⟩⟩, ⟨.polynomial 64, [52, 15, 18], ⟨89, true, (13217/25000)⟩⟩, ⟨.polynomial 2, [29, 94, 57], ⟨235, true, (107087/200000)⟩⟩, ⟨.polynomial 65, [30, 60, 90], ⟨123, true, (60577/125000)⟩⟩, ⟨.polynomial 66, [31, 60, 58], ⟨239, true, (514453/1000000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (514453/1000000)⟩, ⟨123, true, (60577/125000)⟩, ⟨235, true, (107087/200000)⟩, ⟨89, true, (13217/25000)⟩, ⟨58, true, (510609/1000000)⟩, ⟨15, true, (54433/125000)⟩, ⟨49, true, (593091/1000000)⟩, ⟨47, true, (463077/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [55, 62, 26], ⟨124, true, (303211/500000)⟩⟩, ⟨.polynomial 68, [53, 15, 90], ⟨125, true, (58667/125000)⟩⟩, ⟨.polynomial 69, [99, 33, 26], ⟨258, true, (480147/1000000)⟩⟩, ⟨.polynomial 107, [54, 16, 92], ⟨135, true, (54607/100000)⟩⟩, ⟨.polynomial 70, [33, 62, 93], ⟨145, true, (74493/200000)⟩⟩, ⟨.polynomial 72, [94, 92, 16], ⟨156, true, (368399/1000000)⟩⟩, ⟨.polynomial 73, [95, 34, 16], ⟨158, true, (404577/1000000)⟩⟩, ⟨.polynomial 74, [94, 93, 30], ⟨569, true, (66753/200000)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (66753/200000)⟩, ⟨158, true, (404577/1000000)⟩, ⟨156, true, (368399/1000000)⟩, ⟨145, true, (74493/200000)⟩, ⟨135, true, (54607/100000)⟩, ⟨258, true, (480147/1000000)⟩, ⟨125, true, (58667/125000)⟩, ⟨124, true, (303211/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 113, [115, 107, 113, 14, 90], ⟨29, true, (93367/1000000)⟩⟩, ⟨.polynomial 6, [10, 102, 107, 104, 48], ⟨138, true, (145617/1000000)⟩⟩, ⟨.polynomial 75, [108, 51, 10, 76, 89], ⟨389, true, (2014/15625)⟩⟩, ⟨.polynomial 98, [48, 1, 104, 7, 47], ⟨358, true, (22719/200000)⟩⟩, ⟨.polynomial 7, [114, 103, 61, 105, 47], ⟨48, true, (41089/250000)⟩⟩, ⟨.polynomial 76, [51, 104, 60, 106, 48], ⟨248, true, (34543/250000)⟩⟩, ⟨.polynomial 8, [109, 105, 107, 9, 49], ⟨148, true, (20671/125000)⟩⟩, ⟨.polynomial 77, [64, 104, 115, 10, 96], ⟨457, true, (126879/1000000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (126879/1000000)⟩, ⟨148, true, (20671/125000)⟩, ⟨248, true, (34543/250000)⟩, ⟨48, true, (41089/250000)⟩, ⟨358, true, (22719/200000)⟩, ⟨389, true, (2014/15625)⟩, ⟨138, true, (145617/1000000)⟩, ⟨29, true, (93367/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨457, true, (126879/1000000)⟩, ⟨148, true, (20671/125000)⟩, ⟨248, true, (34543/250000)⟩, ⟨48, true, (41089/250000)⟩, ⟨358, true, (22719/200000)⟩, ⟨389, true, (2014/15625)⟩, ⟨138, true, (145617/1000000)⟩, ⟨29, true, (93367/1000000)⟩, ⟨569, true, (66753/200000)⟩, ⟨158, true, (404577/1000000)⟩, ⟨156, true, (368399/1000000)⟩, ⟨135, true, (54607/100000)⟩, ⟨258, true, (480147/1000000)⟩, ⟨125, true, (58667/125000)⟩, ⟨124, true, (303211/500000)⟩, ⟨123, true, (60577/125000)⟩, ⟨235, true, (107087/200000)⟩, ⟨89, true, (13217/25000)⟩, ⟨58, true, (510609/1000000)⟩, ⟨15, true, (54433/125000)⟩, ⟨49, true, (593091/1000000)⟩, ⟨47, true, (463077/1000000)⟩, ⟨14, true, (13857/25000)⟩, ⟨13, true, (94543/200000)⟩, ⟨178, true, (92897/500000)⟩, ⟨367, true, (164529/1000000)⟩, ⟨137, true, (285629/1000000)⟩, ⟨127, true, (268383/1000000)⟩, ⟨17, true, (31183/125000)⟩, ⟨27, true, (63369/500000)⟩, ⟨368, true, (100473/1000000)⟩, ⟨356, false, (577/1250)⟩, ⟨69, true, (58707/250000)⟩, ⟨67, true, (30797/200000)⟩, ⟨16, true, (227457/1000000)⟩, ⟨689, true, (180893/1000000)⟩, ⟨568, true, (231297/1000000)⟩, ⟨467, true, (54023/250000)⟩, ⟨346, false, (413321/1000000)⟩, ⟨267, true, (55477/500000)⟩, ⟨268, true, (3117/20000)⟩, ⟨169, true, (104449/1000000)⟩, ⟨468, true, (59191/500000)⟩, ⟨345, true, (142383/1000000)⟩, ⟨259, true, (459077/1000000)⟩, ⟨249, true, (79021/125000)⟩, ⟨245, true, (507603/1000000)⟩, ⟨45, true, (130189/250000)⟩, ⟨789, true, (120433/1000000)⟩, ⟨147, true, (76439/500000)⟩, ⟨356, true, (135109/500000)⟩, ⟨126, true, (219399/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 46, 47, 49, 50, 53, 59, 61, 63, 65, 66, 74, 76, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [83, 9, 18, 72, 64], ⟨578, true, (129999/1000000)⟩⟩, ⟨.polynomial 100, [24, 69, 83, 27, 56], ⟨139, true, (75233/500000)⟩⟩, ⟨.polynomial 109, [24, 70, 84, 51, 57], ⟨149, true, (14031/100000)⟩⟩, ⟨.polynomial 114, [17, 78, 54, 81, 64], ⟨146, true, (23487/100000)⟩⟩, ⟨.polynomial 80, [86, 52, 21, 72, 57], ⟨189, true, (13253/100000)⟩⟩, ⟨.polynomial 15, [21, 89, 55, 95, 85, 90, 71], ⟨236, true, (174477/1000000)⟩⟩, ⟨.polynomial 16, [19, 90, 16, 96, 86, 28, 72], ⟨126, true, (224099/1000000)⟩⟩, ⟨.polynomial 17, [87, 27, 15, 97, 51, 91, 73], ⟨269, true, (4397/20000)⟩⟩]
def state51 : List Endpoint := [⟨269, true, (4397/20000)⟩, ⟨126, true, (224099/1000000)⟩, ⟨236, true, (174477/1000000)⟩, ⟨189, true, (13253/100000)⟩, ⟨146, true, (23487/100000)⟩, ⟨149, true, (14031/100000)⟩, ⟨139, true, (75233/500000)⟩, ⟨578, true, (129999/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [19, 92, 18, 93, 83, 55, 73], ⟨356, true, (274367/1000000)⟩⟩, ⟨.polynomial 81, [84, 29, 50, 94, 7, 93, 74], ⟨369, true, (66189/500000)⟩⟩, ⟨.polynomial 82, [78, 57, 83, 29, 7, 93, 73], ⟨147, true, (155759/1000000)⟩⟩, ⟨.polynomial 19, [96, 91, 88, 100, 95, 27, 71], ⟨36, true, (76669/500000)⟩⟩, ⟨.polynomial 83, [96, 24, 54, 101, 15, 92, 72], ⟨68, true, (58379/500000)⟩⟩, ⟨.polynomial 84, [88, 25, 43, 26, 19, 93, 75], ⟨168, true, (17617/125000)⟩⟩, ⟨.polynomial 24, [104, 89, 98, 29, 101, 92, 81], ⟨246, true, (9673/62500)⟩⟩, ⟨.polynomial 25, [104, 90, 95, 38, 102, 26, 76], ⟨56, true, (169513/1000000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (169513/1000000)⟩, ⟨246, true, (9673/62500)⟩, ⟨168, true, (17617/125000)⟩, ⟨68, true, (58379/500000)⟩, ⟨36, true, (76669/500000)⟩, ⟨147, true, (155759/1000000)⟩, ⟨369, true, (66189/500000)⟩, ⟨356, true, (274367/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 26, [63, 91, 0, 94, 100, 27, 83], ⟨456, true, (266397/1000000)⟩⟩, ⟨.polynomial 103, [2, 15, 9, 95, 62, 92, 78], ⟨469, true, (274413/1000000)⟩⟩, ⟨.polynomial 33, [108, 90, 32, 101, 106, 18, 83], ⟨257, true, (346/3125)⟩⟩, ⟨.polynomial 104, [104, 91, 97, 102, 42, 19, 84], ⟨357, true, (3413/20000)⟩⟩, ⟨.polynomial 35, [67, 88, 39, 93, 42, 89, 77], ⟨79, true, (126241/500000)⟩⟩, ⟨.polynomial 105, [95, 0, 39, 94, 24, 90, 87], ⟨789, true, (125003/1000000)⟩⟩, ⟨.polynomial 36, [68, 90, 35, 95, 36, 91, 79], ⟨279, true, (264661/1000000)⟩⟩, ⟨.polynomial 37, [66, 91, 34, 96, 101, 92, 80], ⟨379, true, (47307/250000)⟩⟩]
def state53 : List Endpoint := [⟨379, true, (47307/250000)⟩, ⟨279, true, (264661/1000000)⟩, ⟨789, true, (125003/1000000)⟩, ⟨79, true, (126241/500000)⟩, ⟨357, true, (3413/20000)⟩, ⟨257, true, (346/3125)⟩, ⟨469, true, (274413/1000000)⟩, ⟨456, true, (266397/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [108, 8, 7], ⟨45, true, (52891/100000)⟩⟩, ⟨.polynomial 39, [109, 59, 21], ⟨14, true, (555327/1000000)⟩⟩, ⟨.polynomial 41, [110, 58, 8], ⟨49, true, (602241/1000000)⟩⟩, ⟨.polynomial 43, [11, 14, 63], ⟨58, true, (8087/15625)⟩⟩, ⟨.polynomial 44, [111, 7, 97], ⟨59, true, (219241/500000)⟩⟩, ⟨.polynomial 45, [23, 109, 20], ⟨235, true, (135461/250000)⟩⟩, ⟨.polynomial 110, [24, 23, 105], ⟨123, true, (61447/125000)⟩⟩, ⟨.polynomial 110, [92, 24, 106], ⟨236, false, (337419/1000000)⟩⟩]
def state54 : List Endpoint := [⟨236, false, (337419/1000000)⟩, ⟨123, true, (61447/125000)⟩, ⟨235, true, (135461/250000)⟩, ⟨59, true, (219241/500000)⟩, ⟨58, true, (8087/15625)⟩, ⟨49, true, (602241/1000000)⟩, ⟨14, true, (555327/1000000)⟩, ⟨45, true, (52891/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 115, [26, 24, 22], ⟨239, true, (105341/200000)⟩⟩, ⟨.polynomial 46, [18, 113, 16], ⟨245, true, (102833/200000)⟩⟩, ⟨.polynomial 88, [19, 27, 30], ⟨124, true, (613737/1000000)⟩⟩, ⟨.polynomial 47, [20, 74, 72], ⟨247, true, (240907/500000)⟩⟩, ⟨.polynomial 89, [21, 28, 18], ⟨249, true, (649031/1000000)⟩⟩, ⟨.polynomial 48, [18, 64, 109], ⟨125, true, (472103/1000000)⟩⟩, ⟨.polynomial 50, [19, 15, 107], ⟨259, true, (468381/1000000)⟩⟩, ⟨.polynomial 90, [32, 79, 25], ⟨128, true, (104177/200000)⟩⟩]
def state55 : List Endpoint := [⟨128, true, (104177/200000)⟩, ⟨259, true, (468381/1000000)⟩, ⟨125, true, (472103/1000000)⟩, ⟨249, true, (649031/1000000)⟩, ⟨247, true, (240907/500000)⟩, ⟨124, true, (613737/1000000)⟩, ⟨245, true, (102833/200000)⟩, ⟨239, true, (105341/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [80, 32, 75], ⟨289, true, (556593/1000000)⟩⟩, ⟨.polynomial 111, [21, 67, 113], ⟨135, true, (549279/1000000)⟩⟩, ⟨.polynomial 52, [22, 18, 111], ⟨359, true, (226439/500000)⟩⟩, ⟨.polynomial 53, [43, 32, 115], ⟨145, true, (187819/500000)⟩⟩, ⟨.polynomial 55, [116, 43, 68], ⟨158, true, (408793/1000000)⟩⟩, ⟨.polynomial 112, [13, 83], ⟨234, false, (566167/1000000)⟩⟩, ⟨.polynomial 57, [16, 106], ⟨234, true, (176377/1000000)⟩⟩, ⟨.polynomial 106, [30, 78], ⟨345, true, (9137/62500)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (9137/62500)⟩, ⟨234, true, (176377/1000000)⟩, ⟨234, false, (566167/1000000)⟩, ⟨158, true, (408793/1000000)⟩, ⟨145, true, (187819/500000)⟩, ⟨359, true, (226439/500000)⟩, ⟨135, true, (549279/1000000)⟩, ⟨289, true, (556593/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨345, true, (9137/62500)⟩, ⟨234, true, (176377/1000000)⟩, ⟨234, false, (566167/1000000)⟩, ⟨158, true, (408793/1000000)⟩, ⟨145, true, (187819/500000)⟩, ⟨359, true, (226439/500000)⟩, ⟨135, true, (549279/1000000)⟩, ⟨289, true, (556593/1000000)⟩, ⟨128, true, (104177/200000)⟩, ⟨259, true, (468381/1000000)⟩, ⟨125, true, (472103/1000000)⟩, ⟨249, true, (649031/1000000)⟩, ⟨247, true, (240907/500000)⟩, ⟨124, true, (613737/1000000)⟩, ⟨245, true, (102833/200000)⟩, ⟨239, true, (105341/200000)⟩, ⟨123, true, (61447/125000)⟩, ⟨235, true, (135461/250000)⟩, ⟨59, true, (219241/500000)⟩, ⟨58, true, (8087/15625)⟩, ⟨49, true, (602241/1000000)⟩, ⟨14, true, (555327/1000000)⟩, ⟨45, true, (52891/100000)⟩, ⟨379, true, (47307/250000)⟩, ⟨279, true, (264661/1000000)⟩, ⟨789, true, (125003/1000000)⟩, ⟨357, true, (3413/20000)⟩, ⟨257, true, (346/3125)⟩, ⟨469, true, (274413/1000000)⟩, ⟨456, true, (266397/1000000)⟩, ⟨56, true, (169513/1000000)⟩, ⟨246, true, (9673/62500)⟩, ⟨68, true, (58379/500000)⟩, ⟨36, true, (76669/500000)⟩, ⟨147, true, (155759/1000000)⟩, ⟨369, true, (66189/500000)⟩, ⟨356, true, (274367/1000000)⟩, ⟨126, true, (224099/1000000)⟩, ⟨236, true, (174477/1000000)⟩, ⟨189, true, (13253/100000)⟩, ⟨146, true, (23487/100000)⟩, ⟨149, true, (14031/100000)⟩, ⟨139, true, (75233/500000)⟩, ⟨148, true, (20671/125000)⟩, ⟨248, true, (34543/250000)⟩, ⟨48, true, (41089/250000)⟩, ⟨358, true, (22719/200000)⟩, ⟨389, true, (2014/15625)⟩, ⟨138, true, (145617/1000000)⟩, ⟨29, true, (93367/1000000)⟩, ⟨156, true, (368399/1000000)⟩, ⟨258, true, (480147/1000000)⟩, ⟨15, true, (54433/125000)⟩, ⟨47, true, (463077/1000000)⟩, ⟨367, true, (164529/1000000)⟩, ⟨17, true, (31183/125000)⟩, ⟨27, true, (63369/500000)⟩, ⟨67, true, (30797/200000)⟩, ⟨16, true, (227457/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 58, 60, 67, 69, 73, 76, 77, 81, 82, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [4], ⟨134, false, (312181/500000)⟩⟩, ⟨.polynomial 93, [7], ⟨345, false, (450721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [76, 84, 60, 35, 47, 85, 45], ⟨468, true, (30021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [64, 57, 60, 36, 92, 45, 78], ⟨169, true, (21069/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [76, 44, 62, 95, 97, 48, 12], ⟨268, true, (39907/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 84, 60, 95, 99, 92, 42], ⟨267, true, (55811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 85, 61, 96, 98, 6, 91], ⟨347, true, (41783/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [78, 86, 62, 97, 29, 11], ⟨457, true, (128487/1000000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (128487/1000000)⟩, ⟨347, true, (41783/200000)⟩, ⟨267, true, (55811/500000)⟩, ⟨268, true, (39907/250000)⟩, ⟨169, true, (21069/200000)⟩, ⟨468, true, (30021/250000)⟩, ⟨345, false, (450721/1000000)⟩, ⟨134, false, (312181/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [79, 87, 63, 98, 27, 11], ⟨578, true, (65793/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [77, 91, 46, 47, 11, 8], ⟨346, false, (5029/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [78, 92, 47, 48, 23, 95], ⟨146, true, (47819/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [79, 93, 48, 49, 23, 4, 45], ⟨467, true, (220287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [80, 94, 49, 50, 63, 58, 15], ⟨568, true, (24437/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 95, 50, 51, 37, 36, 88], ⟨679, true, (75169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 96, 51, 52, 21, 61, 53], ⟨689, true, (38127/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 44, 102, 46, 110, 36, 67], ⟨16, true, (3627/15625)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (3627/15625)⟩, ⟨689, true, (38127/200000)⟩, ⟨679, true, (75169/500000)⟩, ⟨568, true, (24437/100000)⟩, ⟨467, true, (220287/1000000)⟩, ⟨146, true, (47819/200000)⟩, ⟨346, false, (5029/12500)⟩, ⟨578, true, (65793/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [83, 45, 103, 47, 72, 69, 106], ⟨67, true, (31181/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [84, 46, 104, 48, 66, 37, 35], ⟨69, true, (59841/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [85, 47, 105, 49, 87, 18], ⟨356, false, (114847/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 8, 56, 50, 107, 102, 67], ⟨368, true, (51169/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [84, 99, 54, 12, 117, 116, 115], ⟨27, true, (127159/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [84, 97, 101, 13, 42, 73, 110], ⟨17, true, (254261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [85, 98, 102, 14, 35, 32, 108], ⟨127, true, (136653/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [86, 99, 103, 15, 108, 29, 65], ⟨137, true, (289119/1000000)⟩⟩]
def state59 : List Endpoint := [⟨137, true, (289119/1000000)⟩, ⟨127, true, (136653/500000)⟩, ⟨17, true, (254261/1000000)⟩, ⟨27, true, (127159/1000000)⟩, ⟨368, true, (51169/500000)⟩, ⟨356, false, (114847/250000)⟩, ⟨69, true, (59841/250000)⟩, ⟨67, true, (31181/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨137, true, (289119/1000000)⟩, ⟨127, true, (136653/500000)⟩, ⟨17, true, (254261/1000000)⟩, ⟨27, true, (127159/1000000)⟩, ⟨368, true, (51169/500000)⟩, ⟨356, false, (114847/250000)⟩, ⟨69, true, (59841/250000)⟩, ⟨67, true, (31181/200000)⟩, ⟨16, true, (3627/15625)⟩, ⟨689, true, (38127/200000)⟩, ⟨679, true, (75169/500000)⟩, ⟨568, true, (24437/100000)⟩, ⟨467, true, (220287/1000000)⟩, ⟨146, true, (47819/200000)⟩, ⟨346, false, (5029/12500)⟩, ⟨578, true, (65793/500000)⟩, ⟨457, true, (128487/1000000)⟩, ⟨267, true, (55811/500000)⟩, ⟨268, true, (39907/250000)⟩, ⟨169, true, (21069/200000)⟩, ⟨468, true, (30021/250000)⟩, ⟨345, false, (450721/1000000)⟩, ⟨134, false, (312181/500000)⟩, ⟨345, true, (9137/62500)⟩, ⟨234, true, (176377/1000000)⟩, ⟨234, false, (566167/1000000)⟩, ⟨158, true, (408793/1000000)⟩, ⟨359, true, (226439/500000)⟩, ⟨259, true, (468381/1000000)⟩, ⟨249, true, (649031/1000000)⟩, ⟨245, true, (102833/200000)⟩, ⟨239, true, (105341/200000)⟩, ⟨123, true, (61447/125000)⟩, ⟨235, true, (135461/250000)⟩, ⟨45, true, (52891/100000)⟩, ⟨789, true, (125003/1000000)⟩, ⟨357, true, (3413/20000)⟩, ⟨257, true, (346/3125)⟩, ⟨469, true, (274413/1000000)⟩, ⟨56, true, (169513/1000000)⟩, ⟨246, true, (9673/62500)⟩, ⟨68, true, (58379/500000)⟩, ⟨36, true, (76669/500000)⟩, ⟨147, true, (155759/1000000)⟩, ⟨369, true, (66189/500000)⟩, ⟨356, true, (274367/1000000)⟩, ⟨126, true, (224099/1000000)⟩, ⟨189, true, (13253/100000)⟩, ⟨149, true, (14031/100000)⟩, ⟨148, true, (20671/125000)⟩, ⟨358, true, (22719/200000)⟩, ⟨156, true, (368399/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 35, 38, 39, 40, 41, 46, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 67, 70, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 69, 73, 16, 77, 45, 44], ⟨367, true, (33533/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 70, 74, 17, 14, 52, 20], ⟨167, true, (36971/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 71, 75, 18, 51, 28, 49], ⟨178, true, (97233/500000)⟩⟩, ⟨.polynomial 60, [45, 11, 78], ⟨13, true, (239233/500000)⟩⟩, ⟨.polynomial 61, [87, 12, 17], ⟨14, true, (564223/1000000)⟩⟩, ⟨.polynomial 94, [88, 12, 17], ⟨47, true, (58649/125000)⟩⟩, ⟨.polynomial 62, [89, 12, 44], ⟨49, true, (606777/1000000)⟩⟩, ⟨.polynomial 1, [89, 9, 79], ⟨15, true, (440261/1000000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (440261/1000000)⟩, ⟨49, true, (606777/1000000)⟩, ⟨47, true, (58649/125000)⟩, ⟨14, true, (564223/1000000)⟩, ⟨13, true, (239233/500000)⟩, ⟨178, true, (97233/500000)⟩, ⟨167, true, (36971/200000)⟩, ⟨367, true, (33533/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [47, 49, 19], ⟨58, true, (530641/1000000)⟩⟩, ⟨.polynomial 64, [50, 15, 18], ⟨89, true, (546757/1000000)⟩⟩, ⟨.polynomial 96, [50, 56, 23], ⟨124, true, (308981/500000)⟩⟩, ⟨.polynomial 67, [51, 28, 23], ⟨247, true, (486677/1000000)⟩⟩, ⟨.polynomial 68, [49, 13, 84], ⟨125, true, (238513/500000)⟩⟩, ⟨.polynomial 69, [92, 31, 24], ⟨258, true, (248499/500000)⟩⟩, ⟨.polynomial 107, [50, 14, 86], ⟨135, true, (552769/1000000)⟩⟩, ⟨.polynomial 70, [31, 58, 87], ⟨145, true, (188623/500000)⟩⟩]
def state61 : List Endpoint := [⟨145, true, (188623/500000)⟩, ⟨135, true, (552769/1000000)⟩, ⟨258, true, (248499/500000)⟩, ⟨125, true, (238513/500000)⟩, ⟨247, true, (486677/1000000)⟩, ⟨124, true, (308981/500000)⟩, ⟨89, true, (546757/1000000)⟩, ⟨58, true, (530641/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [88, 86, 14], ⟨156, true, (74171/200000)⟩⟩, ⟨.polynomial 73, [89, 32, 14], ⟨158, true, (104763/250000)⟩⟩, ⟨.polynomial 74, [88, 87, 28], ⟨569, true, (168169/500000)⟩⟩, ⟨.polynomial 113, [108, 100, 106, 12, 84], ⟨29, true, (95061/1000000)⟩⟩, ⟨.polynomial 6, [52, 96, 100, 98, 45], ⟨138, true, (153617/1000000)⟩⟩, ⟨.polynomial 75, [101, 48, 52, 71, 83], ⟨389, true, (2131/15625)⟩⟩, ⟨.polynomial 98, [45, 1, 98, 7, 44], ⟨358, true, (3697/31250)⟩⟩, ⟨.polynomial 7, [107, 97, 57, 99, 44], ⟨48, true, (84519/500000)⟩⟩]
def state62 : List Endpoint := [⟨48, true, (84519/500000)⟩, ⟨358, true, (3697/31250)⟩, ⟨389, true, (2131/15625)⟩, ⟨138, true, (153617/1000000)⟩, ⟨29, true, (95061/1000000)⟩, ⟨569, true, (168169/500000)⟩, ⟨158, true, (104763/250000)⟩, ⟨156, true, (74171/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 76, [48, 98, 54, 100, 45], ⟨248, true, (142483/1000000)⟩⟩, ⟨.polynomial 8, [103, 99, 101, 9, 46], ⟨148, true, (84687/500000)⟩⟩, ⟨.polynomial 77, [60, 98, 108, 10, 90], ⟨457, true, (32179/250000)⟩⟩, ⟨.polynomial 78, [109, 9, 18, 99, 91], ⟨578, true, (1349/10000)⟩⟩, ⟨.polynomial 116, [115, 76, 109, 17, 93], ⟨129, true, (23461/250000)⟩⟩, ⟨.polynomial 100, [25, 97, 110, 29, 84], ⟨139, true, (1523/10000)⟩⟩, ⟨.polynomial 114, [19, 105, 76, 108, 91], ⟨146, true, (47939/200000)⟩⟩, ⟨.polynomial 79, [24, 99, 112, 104, 84], ⟨149, true, (71437/500000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (71437/500000)⟩, ⟨146, true, (47939/200000)⟩, ⟨139, true, (1523/10000)⟩, ⟨129, true, (23461/250000)⟩, ⟨578, true, (1349/10000)⟩, ⟨457, true, (32179/250000)⟩, ⟨148, true, (84687/500000)⟩, ⟨248, true, (142483/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 80, [113, 67, 22, 100, 85], ⟨189, true, (68577/500000)⟩⟩, ⟨.polynomial 15, [66, 116, 78, 122, 112, 117, 99], ⟨236, true, (176311/1000000)⟩⟩, ⟨.polynomial 16, [21, 117, 17, 123, 113, 29, 100], ⟨126, true, (4541/20000)⟩⟩, ⟨.polynomial 17, [114, 28, 16, 124, 63, 118, 101], ⟨269, true, (4471/20000)⟩⟩, ⟨.polynomial 18, [21, 119, 19, 120, 111, 70, 101], ⟨356, true, (138577/500000)⟩⟩, ⟨.polynomial 81, [112, 30, 56, 121, 7, 120, 102], ⟨369, true, (26929/200000)⟩⟩, ⟨.polynomial 82, [106, 72, 111, 30, 6, 120, 101], ⟨147, true, (157963/1000000)⟩⟩, ⟨.polynomial 19, [123, 118, 116, 127, 122, 72, 99], ⟨36, true, (77101/500000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (77101/500000)⟩, ⟨147, true, (157963/1000000)⟩, ⟨369, true, (26929/200000)⟩, ⟨356, true, (138577/500000)⟩, ⟨269, true, (4471/20000)⟩, ⟨126, true, (4541/20000)⟩, ⟨236, true, (176311/1000000)⟩, ⟨189, true, (68577/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨36, true, (77101/500000)⟩, ⟨147, true, (157963/1000000)⟩, ⟨369, true, (26929/200000)⟩, ⟨356, true, (138577/500000)⟩, ⟨269, true, (4471/20000)⟩, ⟨126, true, (4541/20000)⟩, ⟨236, true, (176311/1000000)⟩, ⟨189, true, (68577/500000)⟩, ⟨149, true, (71437/500000)⟩, ⟨146, true, (47939/200000)⟩, ⟨139, true, (1523/10000)⟩, ⟨129, true, (23461/250000)⟩, ⟨578, true, (1349/10000)⟩, ⟨457, true, (32179/250000)⟩, ⟨148, true, (84687/500000)⟩, ⟨248, true, (142483/1000000)⟩, ⟨48, true, (84519/500000)⟩, ⟨358, true, (3697/31250)⟩, ⟨389, true, (2131/15625)⟩, ⟨138, true, (153617/1000000)⟩, ⟨29, true, (95061/1000000)⟩, ⟨156, true, (74171/200000)⟩, ⟨135, true, (552769/1000000)⟩, ⟨258, true, (248499/500000)⟩, ⟨125, true, (238513/500000)⟩, ⟨247, true, (486677/1000000)⟩, ⟨124, true, (308981/500000)⟩, ⟨58, true, (530641/1000000)⟩, ⟨15, true, (440261/1000000)⟩, ⟨47, true, (58649/125000)⟩, ⟨14, true, (564223/1000000)⟩, ⟨13, true, (239233/500000)⟩, ⟨178, true, (97233/500000)⟩, ⟨367, true, (33533/200000)⟩, ⟨137, true, (289119/1000000)⟩, ⟨127, true, (136653/500000)⟩, ⟨17, true, (254261/1000000)⟩, ⟨27, true, (127159/1000000)⟩, ⟨368, true, (51169/500000)⟩, ⟨356, false, (114847/250000)⟩, ⟨69, true, (59841/250000)⟩, ⟨67, true, (31181/200000)⟩, ⟨16, true, (3627/15625)⟩, ⟨689, true, (38127/200000)⟩, ⟨568, true, (24437/100000)⟩, ⟨467, true, (220287/1000000)⟩, ⟨346, false, (5029/12500)⟩, ⟨267, true, (55811/500000)⟩, ⟨268, true, (39907/250000)⟩, ⟨468, true, (30021/250000)⟩, ⟨345, true, (9137/62500)⟩, ⟨249, true, (649031/1000000)⟩, ⟨123, true, (61447/125000)⟩, ⟨45, true, (52891/100000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨37, false, (2867/4000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 57, 58, 60, 63, 69, 72, 74, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 83, [85, 23, 49, 90, 16, 81, 62], ⟨68, true, (12009/100000)⟩⟩, ⟨.polynomial 84, [78, 24, 39, 25, 20, 82, 65], ⟨168, true, (36563/250000)⟩⟩, ⟨.polynomial 24, [93, 79, 87, 54, 90, 82, 71], ⟨246, true, (155757/1000000)⟩⟩, ⟨.polynomial 25, [93, 80, 84, 34, 91, 25, 66], ⟨56, true, (85641/500000)⟩⟩, ⟨.polynomial 26, [57, 81, 0, 84, 89, 26, 73], ⟨456, true, (53941/200000)⟩⟩, ⟨.polynomial 103, [2, 15, 9, 85, 56, 82, 68], ⟨469, true, (279981/1000000)⟩⟩, ⟨.polynomial 117, [31, 79, 81, 30, 57, 80, 65], ⟨279, true, (269571/1000000)⟩⟩, ⟨.polynomial 33, [98, 81, 33, 91, 96, 20, 74], ⟨257, true, (899/8000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (899/8000)⟩, ⟨279, true, (269571/1000000)⟩, ⟨469, true, (279981/1000000)⟩, ⟨456, true, (53941/200000)⟩, ⟨56, true, (85641/500000)⟩, ⟨246, true, (155757/1000000)⟩, ⟨168, true, (36563/250000)⟩, ⟨68, true, (12009/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 104, [94, 82, 88, 92, 39, 21, 75], ⟨357, true, (172791/1000000)⟩⟩, ⟨.polynomial 35, [62, 79, 37, 84, 39, 80, 68], ⟨79, true, (256309/1000000)⟩⟩, ⟨.polynomial 105, [86, 0, 37, 85, 26, 81, 78], ⟨789, true, (2577/20000)⟩⟩, ⟨.polynomial 37, [61, 81, 33, 86, 91, 82, 70], ⟨379, true, (23873/125000)⟩⟩, ⟨.polynomial 38, [97, 8, 7], ⟨45, true, (533987/1000000)⟩⟩, ⟨.polynomial 39, [98, 55, 22], ⟨14, true, (564823/1000000)⟩⟩, ⟨.polynomial 41, [99, 54, 8], ⟨49, true, (122469/200000)⟩⟩, ⟨.polynomial 43, [11, 14, 59], ⟨58, true, (267871/500000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (267871/500000)⟩, ⟨49, true, (122469/200000)⟩, ⟨14, true, (564823/1000000)⟩, ⟨45, true, (533987/1000000)⟩, ⟨379, true, (23873/125000)⟩, ⟨789, true, (2577/20000)⟩, ⟨79, true, (256309/1000000)⟩, ⟨357, true, (172791/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [100, 6, 87], ⟨59, true, (442309/1000000)⟩⟩, ⟨.polynomial 45, [23, 98, 20], ⟨235, true, (109293/200000)⟩⟩, ⟨.polynomial 110, [24, 23, 95], ⟨123, true, (496361/1000000)⟩⟩, ⟨.polynomial 110, [82, 24, 96], ⟨236, false, (83617/250000)⟩⟩, ⟨.polynomial 115, [26, 24, 22], ⟨239, true, (267253/500000)⟩⟩, ⟨.polynomial 46, [18, 102, 16], ⟨245, true, (259231/500000)⟩⟩, ⟨.polynomial 88, [19, 27, 31], ⟨124, true, (311251/500000)⟩⟩, ⟨.polynomial 47, [20, 70, 68], ⟨247, true, (243833/500000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (243833/500000)⟩, ⟨124, true, (311251/500000)⟩, ⟨245, true, (259231/500000)⟩, ⟨239, true, (267253/500000)⟩, ⟨236, false, (83617/250000)⟩, ⟨123, true, (496361/1000000)⟩, ⟨235, true, (109293/200000)⟩, ⟨59, true, (442309/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 89, [21, 28, 18], ⟨249, true, (82411/125000)⟩⟩, ⟨.polynomial 48, [17, 60, 99], ⟨125, true, (478681/1000000)⟩⟩, ⟨.polynomial 50, [18, 19, 97], ⟨259, true, (237473/500000)⟩⟩, ⟨.polynomial 90, [32, 75, 25], ⟨128, true, (53293/100000)⟩⟩, ⟨.polynomial 51, [76, 32, 71], ⟨289, true, (573813/1000000)⟩⟩, ⟨.polynomial 111, [20, 63, 103], ⟨135, true, (55491/100000)⟩⟩, ⟨.polynomial 52, [21, 18, 101], ⟨359, true, (18271/40000)⟩⟩, ⟨.polynomial 53, [44, 32, 105], ⟨145, true, (379679/1000000)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (379679/1000000)⟩, ⟨359, true, (18271/40000)⟩, ⟨135, true, (55491/100000)⟩, ⟨289, true, (573813/1000000)⟩, ⟨128, true, (53293/100000)⟩, ⟨259, true, (237473/500000)⟩, ⟨125, true, (478681/1000000)⟩, ⟨249, true, (82411/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 55, [106, 44, 64], ⟨158, true, (211183/500000)⟩⟩, ⟨.polynomial 112, [13, 79], ⟨234, false, (137817/250000)⟩⟩, ⟨.polynomial 57, [16, 96], ⟨234, true, (177881/1000000)⟩⟩, ⟨.polynomial 106, [30, 74], ⟨345, true, (148591/1000000)⟩⟩, ⟨.polynomial 92, [4], ⟨134, false, (620321/1000000)⟩⟩, ⟨.polynomial 93, [7], ⟨345, false, (44509/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [107, 115, 80, 38, 54, 116, 52], ⟨468, true, (30447/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [95, 72, 80, 39, 122, 49, 109], ⟨169, true, (52949/500000)⟩⟩]
def state69 : List Endpoint := [⟨169, true, (52949/500000)⟩, ⟨468, true, (30447/250000)⟩, ⟨345, false, (44509/100000)⟩, ⟨134, false, (620321/1000000)⟩, ⟨345, true, (148591/1000000)⟩, ⟨234, true, (177881/1000000)⟩, ⟨234, false, (137817/250000)⟩, ⟨158, true, (211183/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨169, true, (52949/500000)⟩, ⟨468, true, (30447/250000)⟩, ⟨345, false, (44509/100000)⟩, ⟨134, false, (620321/1000000)⟩, ⟨345, true, (148591/1000000)⟩, ⟨234, true, (177881/1000000)⟩, ⟨234, false, (137817/250000)⟩, ⟨158, true, (211183/500000)⟩, ⟨145, true, (379679/1000000)⟩, ⟨359, true, (18271/40000)⟩, ⟨135, true, (55491/100000)⟩, ⟨289, true, (573813/1000000)⟩, ⟨128, true, (53293/100000)⟩, ⟨259, true, (237473/500000)⟩, ⟨125, true, (478681/1000000)⟩, ⟨249, true, (82411/125000)⟩, ⟨247, true, (243833/500000)⟩, ⟨124, true, (311251/500000)⟩, ⟨245, true, (259231/500000)⟩, ⟨239, true, (267253/500000)⟩, ⟨123, true, (496361/1000000)⟩, ⟨235, true, (109293/200000)⟩, ⟨59, true, (442309/1000000)⟩, ⟨58, true, (267871/500000)⟩, ⟨49, true, (122469/200000)⟩, ⟨14, true, (564823/1000000)⟩, ⟨45, true, (533987/1000000)⟩, ⟨379, true, (23873/125000)⟩, ⟨789, true, (2577/20000)⟩, ⟨357, true, (172791/1000000)⟩, ⟨257, true, (899/8000)⟩, ⟨279, true, (269571/1000000)⟩, ⟨469, true, (279981/1000000)⟩, ⟨456, true, (53941/200000)⟩, ⟨56, true, (85641/500000)⟩, ⟨246, true, (155757/1000000)⟩, ⟨68, true, (12009/100000)⟩, ⟨36, true, (77101/500000)⟩, ⟨147, true, (157963/1000000)⟩, ⟨356, true, (138577/500000)⟩, ⟨126, true, (4541/20000)⟩, ⟨236, true, (176311/1000000)⟩, ⟨189, true, (68577/500000)⟩, ⟨149, true, (71437/500000)⟩, ⟨146, true, (47939/200000)⟩, ⟨139, true, (1523/10000)⟩, ⟨129, true, (23461/250000)⟩, ⟨148, true, (84687/500000)⟩, ⟨248, true, (142483/1000000)⟩, ⟨358, true, (3697/31250)⟩, ⟨389, true, (2131/15625)⟩, ⟨138, true, (153617/1000000)⟩, ⟨29, true, (95061/1000000)⟩, ⟨156, true, (74171/200000)⟩, ⟨258, true, (248499/500000)⟩, ⟨15, true, (440261/1000000)⟩, ⟨47, true, (58649/125000)⟩, ⟨17, true, (254261/1000000)⟩, ⟨27, true, (127159/1000000)⟩, ⟨16, true, (3627/15625)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 54, 55, 57, 58, 59, 60, 61, 63, 68, 69, 76, 77, 82, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [72, 44, 59, 90, 92, 48, 12], ⟨268, true, (162731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 80, 58, 90, 94, 87, 41], ⟨267, true, (112041/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 81, 59, 91, 93, 6, 87], ⟨347, true, (26329/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [74, 82, 60, 92, 29, 11], ⟨457, true, (129783/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [75, 83, 61, 93, 27, 11], ⟨578, true, (27219/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [73, 87, 45, 46, 11, 8], ⟨346, false, (395323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [74, 88, 46, 47, 23, 91], ⟨146, true, (242341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [75, 89, 47, 48, 23, 4, 45], ⟨467, true, (5577/25000)⟩⟩]
def state70 : List Endpoint := [⟨467, true, (5577/25000)⟩, ⟨146, true, (242341/1000000)⟩, ⟨346, false, (395323/1000000)⟩, ⟨578, true, (27219/200000)⟩, ⟨457, true, (129783/1000000)⟩, ⟨347, true, (26329/125000)⟩, ⟨267, true, (112041/1000000)⟩, ⟨268, true, (162731/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 90, 48, 49, 62, 57, 15], ⟨568, true, (254019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 91, 49, 50, 40, 36, 84], ⟨679, true, (152079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 92, 50, 51, 21, 60, 52], ⟨689, true, (39749/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [78, 44, 97, 46, 105, 36, 66], ⟨16, true, (117491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [79, 45, 98, 47, 70, 68, 101], ⟨67, true, (2454/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [80, 46, 99, 48, 65, 37, 35], ⟨69, true, (243167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [81, 47, 100, 49, 83, 18], ⟨356, false, (457993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 8, 55, 50, 102, 98, 66], ⟨368, true, (103827/1000000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (103827/1000000)⟩, ⟨356, false, (457993/1000000)⟩, ⟨69, true, (243167/1000000)⟩, ⟨67, true, (2454/15625)⟩, ⟨16, true, (117491/500000)⟩, ⟨689, true, (39749/200000)⟩, ⟨679, true, (152079/1000000)⟩, ⟨568, true, (254019/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [80, 95, 54, 12, 112, 111, 110], ⟨27, true, (3187/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [81, 96, 55, 13, 90, 89], ⟨47, false, (152099/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [81, 94, 98, 14, 43, 73, 106], ⟨17, true, (2057/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [82, 95, 99, 15, 36, 33, 65], ⟨127, true, (138443/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [83, 96, 100, 16, 105, 30, 65], ⟨137, true, (291347/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [84, 97, 101, 17, 14, 74, 21], ⟨167, true, (186329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [85, 98, 102, 18, 69, 29, 64], ⟨178, true, (200759/1000000)⟩⟩, ⟨.polynomial 60, [60, 11, 105], ⟨13, true, (60273/125000)⟩⟩]
def state72 : List Endpoint := [⟨13, true, (60273/125000)⟩, ⟨178, true, (200759/1000000)⟩, ⟨167, true, (186329/1000000)⟩, ⟨137, true, (291347/1000000)⟩, ⟨127, true, (138443/500000)⟩, ⟨17, true, (2057/8000)⟩, ⟨47, false, (152099/250000)⟩, ⟨27, true, (3187/25000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨13, true, (60273/125000)⟩, ⟨178, true, (200759/1000000)⟩, ⟨167, true, (186329/1000000)⟩, ⟨137, true, (291347/1000000)⟩, ⟨127, true, (138443/500000)⟩, ⟨17, true, (2057/8000)⟩, ⟨47, false, (152099/250000)⟩, ⟨27, true, (3187/25000)⟩, ⟨368, true, (103827/1000000)⟩, ⟨356, false, (457993/1000000)⟩, ⟨69, true, (243167/1000000)⟩, ⟨67, true, (2454/15625)⟩, ⟨16, true, (117491/500000)⟩, ⟨689, true, (39749/200000)⟩, ⟨679, true, (152079/1000000)⟩, ⟨568, true, (254019/1000000)⟩, ⟨467, true, (5577/25000)⟩, ⟨146, true, (242341/1000000)⟩, ⟨346, false, (395323/1000000)⟩, ⟨578, true, (27219/200000)⟩, ⟨457, true, (129783/1000000)⟩, ⟨267, true, (112041/1000000)⟩, ⟨268, true, (162731/1000000)⟩, ⟨169, true, (52949/500000)⟩, ⟨468, true, (30447/250000)⟩, ⟨345, false, (44509/100000)⟩, ⟨134, false, (620321/1000000)⟩, ⟨345, true, (148591/1000000)⟩, ⟨234, true, (177881/1000000)⟩, ⟨234, false, (137817/250000)⟩, ⟨359, true, (18271/40000)⟩, ⟨259, true, (237473/500000)⟩, ⟨249, true, (82411/125000)⟩, ⟨245, true, (259231/500000)⟩, ⟨239, true, (267253/500000)⟩, ⟨123, true, (496361/1000000)⟩, ⟨235, true, (109293/200000)⟩, ⟨45, true, (533987/1000000)⟩, ⟨789, true, (2577/20000)⟩, ⟨357, true, (172791/1000000)⟩, ⟨257, true, (899/8000)⟩, ⟨469, true, (279981/1000000)⟩, ⟨56, true, (85641/500000)⟩, ⟨246, true, (155757/1000000)⟩, ⟨68, true, (12009/100000)⟩, ⟨147, true, (157963/1000000)⟩, ⟨356, true, (138577/500000)⟩, ⟨126, true, (4541/20000)⟩, ⟨149, true, (71437/500000)⟩, ⟨358, true, (3697/31250)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 37, 39, 42, 43, 44, 45, 50, 52, 53, 54, 56, 58, 59, 60, 62, 63, 64, 67, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 61, [80, 12, 17], ⟨14, true, (570323/1000000)⟩⟩, ⟨.polynomial 94, [81, 12, 17], ⟨47, true, (29571/62500)⟩⟩, ⟨.polynomial 62, [82, 12, 43], ⟨49, true, (154037/250000)⟩⟩, ⟨.polynomial 1, [82, 8, 72], ⟨15, true, (709/1600)⟩⟩, ⟨.polynomial 63, [46, 48, 19], ⟨58, true, (545391/1000000)⟩⟩, ⟨.polynomial 64, [49, 15, 18], ⟨89, true, (281001/500000)⟩⟩, ⟨.polynomial 96, [49, 53, 23], ⟨124, true, (156287/250000)⟩⟩, ⟨.polynomial 67, [50, 28, 23], ⟨247, true, (245439/500000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (245439/500000)⟩, ⟨124, true, (156287/250000)⟩, ⟨89, true, (281001/500000)⟩, ⟨58, true, (545391/1000000)⟩, ⟨15, true, (709/1600)⟩, ⟨49, true, (154037/250000)⟩, ⟨47, true, (29571/62500)⟩, ⟨14, true, (570323/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 68, [48, 12, 77], ⟨125, true, (482261/1000000)⟩⟩, ⟨.polynomial 69, [85, 31, 24], ⟨258, true, (2039/4000)⟩⟩, ⟨.polynomial 107, [49, 13, 79], ⟨135, true, (278569/500000)⟩⟩, ⟨.polynomial 70, [31, 56, 80], ⟨145, true, (190373/500000)⟩⟩, ⟨.polynomial 72, [81, 79, 14], ⟨156, true, (372329/1000000)⟩⟩, ⟨.polynomial 73, [82, 32, 14], ⟨158, true, (214927/500000)⟩⟩, ⟨.polynomial 74, [81, 80, 28], ⟨569, true, (338079/1000000)⟩⟩, ⟨.polynomial 113, [101, 93, 99, 12, 77], ⟨29, true, (96221/1000000)⟩⟩]
def state74 : List Endpoint := [⟨29, true, (96221/1000000)⟩, ⟨569, true, (338079/1000000)⟩, ⟨158, true, (214927/500000)⟩, ⟨156, true, (372329/1000000)⟩, ⟨145, true, (190373/500000)⟩, ⟨135, true, (278569/500000)⟩, ⟨258, true, (2039/4000)⟩, ⟨125, true, (482261/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 6, [51, 89, 93, 91, 45], ⟨138, true, (9911/62500)⟩⟩, ⟨.polynomial 75, [94, 47, 51, 66, 76], ⟨389, true, (141421/1000000)⟩⟩, ⟨.polynomial 98, [45, 1, 91, 7, 44], ⟨358, true, (15189/125000)⟩⟩, ⟨.polynomial 7, [100, 90, 56, 92, 44], ⟨48, true, (86119/500000)⟩⟩, ⟨.polynomial 76, [48, 91, 53, 93, 45], ⟨248, true, (72749/500000)⟩⟩, ⟨.polynomial 8, [96, 92, 94, 9, 46], ⟨148, true, (21531/125000)⟩⟩, ⟨.polynomial 77, [59, 91, 101, 10, 83], ⟨457, true, (64967/500000)⟩⟩, ⟨.polynomial 78, [102, 9, 18, 92, 84], ⟨578, true, (13853/100000)⟩⟩]
def state75 : List Endpoint := [⟨578, true, (13853/100000)⟩, ⟨457, true, (64967/500000)⟩, ⟨148, true, (21531/125000)⟩, ⟨248, true, (72749/500000)⟩, ⟨48, true, (86119/500000)⟩, ⟨358, true, (15189/125000)⟩, ⟨389, true, (141421/1000000)⟩, ⟨138, true, (9911/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 116, [108, 72, 102, 17, 86], ⟨129, true, (95051/1000000)⟩⟩, ⟨.polynomial 100, [25, 90, 103, 28, 77], ⟨139, true, (3837/25000)⟩⟩, ⟨.polynomial 114, [19, 98, 73, 101, 84], ⟨146, true, (242717/1000000)⟩⟩, ⟨.polynomial 79, [24, 92, 105, 97, 78], ⟨149, true, (144787/1000000)⟩⟩, ⟨.polynomial 80, [106, 66, 22, 93, 79], ⟨189, true, (35263/250000)⟩⟩, ⟨.polynomial 15, [65, 109, 75, 115, 105, 110, 92], ⟨236, true, (35517/200000)⟩⟩, ⟨.polynomial 16, [21, 110, 17, 116, 106, 29, 93], ⟨126, true, (114461/500000)⟩⟩, ⟨.polynomial 17, [107, 28, 16, 117, 62, 111, 94], ⟨269, true, (45221/200000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (45221/200000)⟩, ⟨126, true, (114461/500000)⟩, ⟨236, true, (35517/200000)⟩, ⟨189, true, (35263/250000)⟩, ⟨149, true, (144787/1000000)⟩, ⟨146, true, (242717/1000000)⟩, ⟨139, true, (3837/25000)⟩, ⟨129, true, (95051/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 18, [21, 112, 19, 113, 104, 69, 94], ⟨356, true, (69723/250000)⟩⟩, ⟨.polynomial 81, [105, 30, 56, 114, 7, 113, 95], ⟨369, true, (27233/200000)⟩⟩, ⟨.polynomial 82, [99, 71, 104, 30, 6, 113, 94], ⟨147, true, (159363/1000000)⟩⟩, ⟨.polynomial 19, [116, 111, 109, 120, 115, 71, 92], ⟨36, true, (6193/40000)⟩⟩, ⟨.polynomial 83, [116, 26, 60, 121, 16, 112, 93], ⟨68, true, (122671/1000000)⟩⟩, ⟨.polynomial 84, [109, 27, 45, 28, 20, 113, 96], ⟨168, true, (37533/250000)⟩⟩, ⟨.polynomial 24, [124, 110, 118, 73, 121, 113, 102], ⟨246, true, (39109/250000)⟩⟩, ⟨.polynomial 25, [124, 111, 115, 39, 122, 28, 97], ⟨56, true, (172431/1000000)⟩⟩]
def state77 : List Endpoint := [⟨56, true, (172431/1000000)⟩, ⟨246, true, (39109/250000)⟩, ⟨168, true, (37533/250000)⟩, ⟨68, true, (122671/1000000)⟩, ⟨36, true, (6193/40000)⟩, ⟨147, true, (159363/1000000)⟩, ⟨369, true, (27233/200000)⟩, ⟨356, true, (69723/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨56, true, (172431/1000000)⟩, ⟨246, true, (39109/250000)⟩, ⟨168, true, (37533/250000)⟩, ⟨68, true, (122671/1000000)⟩, ⟨36, true, (6193/40000)⟩, ⟨147, true, (159363/1000000)⟩, ⟨369, true, (27233/200000)⟩, ⟨356, true, (69723/250000)⟩, ⟨269, true, (45221/200000)⟩, ⟨126, true, (114461/500000)⟩, ⟨236, true, (35517/200000)⟩, ⟨189, true, (35263/250000)⟩, ⟨149, true, (144787/1000000)⟩, ⟨146, true, (242717/1000000)⟩, ⟨139, true, (3837/25000)⟩, ⟨129, true, (95051/1000000)⟩, ⟨578, true, (13853/100000)⟩, ⟨457, true, (64967/500000)⟩, ⟨148, true, (21531/125000)⟩, ⟨248, true, (72749/500000)⟩, ⟨48, true, (86119/500000)⟩, ⟨358, true, (15189/125000)⟩, ⟨389, true, (141421/1000000)⟩, ⟨138, true, (9911/62500)⟩, ⟨29, true, (96221/1000000)⟩, ⟨156, true, (372329/1000000)⟩, ⟨135, true, (278569/500000)⟩, ⟨258, true, (2039/4000)⟩, ⟨125, true, (482261/1000000)⟩, ⟨247, true, (245439/500000)⟩, ⟨124, true, (156287/250000)⟩, ⟨58, true, (545391/1000000)⟩, ⟨15, true, (709/1600)⟩, ⟨47, true, (29571/62500)⟩, ⟨14, true, (570323/1000000)⟩, ⟨13, true, (60273/125000)⟩, ⟨178, true, (200759/1000000)⟩, ⟨137, true, (291347/1000000)⟩, ⟨127, true, (138443/500000)⟩, ⟨17, true, (2057/8000)⟩, ⟨47, false, (152099/250000)⟩, ⟨27, true, (3187/25000)⟩, ⟨356, false, (457993/1000000)⟩, ⟨69, true, (243167/1000000)⟩, ⟨67, true, (2454/15625)⟩, ⟨16, true, (117491/500000)⟩, ⟨689, true, (39749/200000)⟩, ⟨568, true, (254019/1000000)⟩, ⟨467, true, (5577/25000)⟩, ⟨346, false, (395323/1000000)⟩, ⟨267, true, (112041/1000000)⟩, ⟨268, true, (162731/1000000)⟩, ⟨345, true, (148591/1000000)⟩, ⟨249, true, (82411/125000)⟩, ⟨45, true, (533987/1000000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 58, 61, 62, 67, 72, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 26, [54, 77, 0, 80, 85, 26, 69], ⟨456, true, (10873/40000)⟩⟩, ⟨.polynomial 103, [2, 15, 9, 81, 54, 78, 64], ⟨469, true, (28361/100000)⟩⟩, ⟨.polynomial 117, [31, 75, 77, 30, 55, 76, 61], ⟨279, true, (272863/1000000)⟩⟩, ⟨.polynomial 33, [94, 77, 33, 87, 92, 20, 70], ⟨257, true, (22683/200000)⟩⟩, ⟨.polynomial 104, [90, 78, 84, 88, 39, 21, 71], ⟨357, true, (174209/1000000)⟩⟩, ⟨.polynomial 35, [59, 75, 37, 80, 39, 76, 64], ⟨79, true, (8083/31250)⟩⟩, ⟨.polynomial 105, [82, 0, 37, 81, 26, 77, 74], ⟨789, true, (65793/500000)⟩⟩, ⟨.polynomial 37, [59, 77, 33, 82, 87, 78, 66], ⟨379, true, (38423/200000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (38423/200000)⟩, ⟨789, true, (65793/500000)⟩, ⟨79, true, (8083/31250)⟩, ⟨357, true, (174209/1000000)⟩, ⟨257, true, (22683/200000)⟩, ⟨279, true, (272863/1000000)⟩, ⟨469, true, (28361/100000)⟩, ⟨456, true, (10873/40000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 38, [93, 8, 7], ⟨45, true, (67157/125000)⟩⟩, ⟨.polynomial 39, [94, 54, 22], ⟨14, true, (570699/1000000)⟩⟩, ⟨.polynomial 41, [95, 53, 8], ⟨49, true, (619777/1000000)⟩⟩, ⟨.polynomial 43, [11, 14, 58], ⟨58, true, (549121/1000000)⟩⟩, ⟨.polynomial 44, [96, 6, 83], ⟨59, true, (27791/62500)⟩⟩, ⟨.polynomial 45, [23, 94, 20], ⟨235, true, (549477/1000000)⟩⟩, ⟨.polynomial 110, [24, 23, 91], ⟨123, true, (499507/1000000)⟩⟩, ⟨.polynomial 110, [78, 24, 92], ⟨236, false, (83149/250000)⟩⟩]
def state79 : List Endpoint := [⟨236, false, (83149/250000)⟩, ⟨123, true, (499507/1000000)⟩, ⟨235, true, (549477/1000000)⟩, ⟨59, true, (27791/62500)⟩, ⟨58, true, (549121/1000000)⟩, ⟨49, true, (619777/1000000)⟩, ⟨14, true, (570699/1000000)⟩, ⟨45, true, (67157/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 115, [26, 24, 22], ⟨239, true, (107971/200000)⟩⟩, ⟨.polynomial 46, [18, 98, 16], ⟨245, true, (521261/1000000)⟩⟩, ⟨.polynomial 88, [19, 27, 31], ⟨124, true, (25123/40000)⟩⟩, ⟨.polynomial 47, [20, 69, 67], ⟨247, true, (491557/1000000)⟩⟩, ⟨.polynomial 89, [21, 28, 18], ⟨249, true, (666151/1000000)⟩⟩, ⟨.polynomial 48, [17, 59, 95], ⟨125, true, (483301/1000000)⟩⟩, ⟨.polynomial 50, [18, 19, 93], ⟨259, true, (239639/500000)⟩⟩, ⟨.polynomial 90, [32, 74, 25], ⟨128, true, (108357/200000)⟩⟩]
def state80 : List Endpoint := [⟨128, true, (108357/200000)⟩, ⟨259, true, (239639/500000)⟩, ⟨125, true, (483301/1000000)⟩, ⟨249, true, (666151/1000000)⟩, ⟨247, true, (491557/1000000)⟩, ⟨124, true, (25123/40000)⟩, ⟨245, true, (521261/1000000)⟩, ⟨239, true, (107971/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 51, [75, 32, 70], ⟨289, true, (587581/1000000)⟩⟩, ⟨.polynomial 111, [20, 62, 99], ⟨135, true, (139639/250000)⟩⟩, ⟨.polynomial 52, [21, 18, 97], ⟨359, true, (114831/250000)⟩⟩, ⟨.polynomial 53, [44, 32, 101], ⟨145, true, (382297/1000000)⟩⟩, ⟨.polynomial 55, [102, 44, 64], ⟨158, true, (432289/1000000)⟩⟩, ⟨.polynomial 112, [13, 78], ⟨234, false, (67759/125000)⟩⟩, ⟨.polynomial 57, [16, 92], ⟨234, true, (89431/500000)⟩⟩, ⟨.polynomial 106, [30, 73], ⟨345, true, (15013/100000)⟩⟩]
def state81 : List Endpoint := [⟨345, true, (15013/100000)⟩, ⟨234, true, (89431/500000)⟩, ⟨234, false, (67759/125000)⟩, ⟨158, true, (432289/1000000)⟩, ⟨145, true, (382297/1000000)⟩, ⟨359, true, (114831/250000)⟩, ⟨135, true, (139639/250000)⟩, ⟨289, true, (587581/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 92, [4], ⟨134, false, (617703/1000000)⟩⟩, ⟨.polynomial 93, [7], ⟨345, false, (110361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [103, 111, 79, 38, 54, 112, 52], ⟨468, true, (24599/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [102, 48, 80, 120, 122, 54, 11], ⟨268, true, (82479/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [76, 84, 80, 121, 119, 48, 106], ⟨169, true, (1662/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [103, 111, 76, 121, 125, 118, 46], ⟨267, true, (112307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [104, 112, 77, 122, 124, 6, 118], ⟨347, true, (105867/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [105, 113, 78, 123, 30, 11], ⟨457, true, (130619/1000000)⟩⟩]
def state82 : List Endpoint := [⟨457, true, (130619/1000000)⟩, ⟨347, true, (105867/500000)⟩, ⟨267, true, (112307/1000000)⟩, ⟨169, true, (1662/15625)⟩, ⟨268, true, (82479/500000)⟩, ⟨468, true, (24599/200000)⟩, ⟨345, false, (110361/250000)⟩, ⟨134, false, (617703/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨457, true, (130619/1000000)⟩, ⟨347, true, (105867/500000)⟩, ⟨267, true, (112307/1000000)⟩, ⟨169, true, (1662/15625)⟩, ⟨268, true, (82479/500000)⟩, ⟨468, true, (24599/200000)⟩, ⟨345, false, (110361/250000)⟩, ⟨134, false, (617703/1000000)⟩, ⟨345, true, (15013/100000)⟩, ⟨234, true, (89431/500000)⟩, ⟨234, false, (67759/125000)⟩, ⟨158, true, (432289/1000000)⟩, ⟨359, true, (114831/250000)⟩, ⟨135, true, (139639/250000)⟩, ⟨289, true, (587581/1000000)⟩, ⟨259, true, (239639/500000)⟩, ⟨125, true, (483301/1000000)⟩, ⟨249, true, (666151/1000000)⟩, ⟨247, true, (491557/1000000)⟩, ⟨124, true, (25123/40000)⟩, ⟨245, true, (521261/1000000)⟩, ⟨239, true, (107971/200000)⟩, ⟨123, true, (499507/1000000)⟩, ⟨235, true, (549477/1000000)⟩, ⟨59, true, (27791/62500)⟩, ⟨58, true, (549121/1000000)⟩, ⟨49, true, (619777/1000000)⟩, ⟨14, true, (570699/1000000)⟩, ⟨45, true, (67157/125000)⟩, ⟨379, true, (38423/200000)⟩, ⟨789, true, (65793/500000)⟩, ⟨357, true, (174209/1000000)⟩, ⟨257, true, (22683/200000)⟩, ⟨279, true, (272863/1000000)⟩, ⟨469, true, (28361/100000)⟩, ⟨456, true, (10873/40000)⟩, ⟨56, true, (172431/1000000)⟩, ⟨246, true, (39109/250000)⟩, ⟨68, true, (122671/1000000)⟩, ⟨36, true, (6193/40000)⟩, ⟨147, true, (159363/1000000)⟩, ⟨356, true, (69723/250000)⟩, ⟨126, true, (114461/500000)⟩, ⟨236, true, (35517/200000)⟩, ⟨189, true, (35263/250000)⟩, ⟨149, true, (144787/1000000)⟩, ⟨139, true, (3837/25000)⟩, ⟨129, true, (95051/1000000)⟩, ⟨148, true, (21531/125000)⟩, ⟨358, true, (15189/125000)⟩, ⟨389, true, (141421/1000000)⟩, ⟨138, true, (9911/62500)⟩, ⟨29, true, (96221/1000000)⟩, ⟨156, true, (372329/1000000)⟩, ⟨258, true, (2039/4000)⟩, ⟨15, true, (709/1600)⟩, ⟨47, true, (29571/62500)⟩, ⟨17, true, (2057/8000)⟩, ⟨27, true, (3187/25000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 52, 54, 55, 58, 61, 62, 63, 64, 65, 67, 72, 73, 79, 81, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [70, 78, 57, 88, 25, 11], ⟨578, true, (27881/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [68, 82, 43, 44, 11, 8], ⟨346, false, (390911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [69, 83, 44, 45, 21, 86], ⟨146, true, (244401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 84, 45, 46, 21, 4, 43], ⟨467, true, (224881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [71, 85, 46, 47, 58, 53, 15], ⟨568, true, (260997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 86, 47, 48, 38, 34, 79], ⟨679, true, (76611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 87, 48, 49, 20, 56, 50], ⟨689, true, (51157/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 42, 92, 44, 100, 34, 62], ⟨16, true, (47353/200000)⟩⟩]
def state83 : List Endpoint := [⟨16, true, (47353/200000)⟩, ⟨689, true, (51157/250000)⟩, ⟨679, true, (76611/500000)⟩, ⟨568, true, (260997/1000000)⟩, ⟨467, true, (224881/1000000)⟩, ⟨146, true, (244401/1000000)⟩, ⟨346, false, (390911/1000000)⟩, ⟨578, true, (27881/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [74, 43, 93, 45, 66, 64, 96], ⟨67, true, (157819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [75, 44, 94, 46, 61, 35, 33], ⟨69, true, (30723/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [76, 45, 95, 47, 78, 18], ⟨356, false, (9141/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 8, 53, 48, 97, 93, 62], ⟨368, true, (26191/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [75, 90, 52, 12, 107, 106, 105], ⟨27, true, (25537/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [76, 91, 53, 13, 85, 84], ⟨47, false, (304121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [76, 89, 93, 14, 41, 69, 101], ⟨17, true, (64719/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [77, 90, 94, 15, 34, 31, 62], ⟨127, true, (69913/250000)⟩⟩]
def state84 : List Endpoint := [⟨127, true, (69913/250000)⟩, ⟨17, true, (64719/250000)⟩, ⟨47, false, (304121/500000)⟩, ⟨27, true, (25537/200000)⟩, ⟨368, true, (26191/250000)⟩, ⟨356, false, (9141/20000)⟩, ⟨69, true, (30723/125000)⟩, ⟨67, true, (157819/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [78, 91, 95, 16, 100, 29, 62], ⟨137, true, (18299/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [79, 92, 96, 17, 14, 70, 20], ⟨167, true, (93659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [80, 93, 97, 18, 66, 29, 62], ⟨178, true, (10283/50000)⟩⟩, ⟨.polynomial 60, [58, 11, 100], ⟨13, true, (48459/100000)⟩⟩, ⟨.polynomial 61, [109, 12, 17], ⟨14, true, (287083/500000)⟩⟩, ⟨.polynomial 94, [110, 12, 17], ⟨47, true, (4757/10000)⟩⟩, ⟨.polynomial 62, [111, 12, 56], ⟨49, true, (311197/500000)⟩⟩, ⟨.polynomial 1, [111, 8, 101], ⟨15, true, (111219/250000)⟩⟩]
def state85 : List Endpoint := [⟨15, true, (111219/250000)⟩, ⟨49, true, (311197/500000)⟩, ⟨47, true, (4757/10000)⟩, ⟨14, true, (287083/500000)⟩, ⟨13, true, (48459/100000)⟩, ⟨178, true, (10283/50000)⟩, ⟨167, true, (93659/500000)⟩, ⟨137, true, (18299/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 63, [60, 62, 19], ⟨58, true, (556099/1000000)⟩⟩, ⟨.polynomial 64, [63, 15, 18], ⟨89, true, (573083/1000000)⟩⟩, ⟨.polynomial 96, [63, 68, 23], ⟨124, true, (629759/1000000)⟩⟩, ⟨.polynomial 67, [64, 29, 23], ⟨247, true, (61703/125000)⟩⟩, ⟨.polynomial 68, [60, 12, 106], ⟨125, true, (486067/1000000)⟩⟩, ⟨.polynomial 69, [114, 33, 24], ⟨258, true, (103791/200000)⟩⟩, ⟨.polynomial 107, [61, 13, 108], ⟨135, true, (559993/1000000)⟩⟩, ⟨.polynomial 70, [31, 71, 109], ⟨145, true, (191491/500000)⟩⟩]
def state86 : List Endpoint := [⟨145, true, (191491/500000)⟩, ⟨135, true, (559993/1000000)⟩, ⟨258, true, (103791/200000)⟩, ⟨125, true, (486067/1000000)⟩, ⟨247, true, (61703/125000)⟩, ⟨124, true, (629759/1000000)⟩, ⟨89, true, (573083/1000000)⟩, ⟨58, true, (556099/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨145, true, (191491/500000)⟩, ⟨135, true, (559993/1000000)⟩, ⟨258, true, (103791/200000)⟩, ⟨125, true, (486067/1000000)⟩, ⟨247, true, (61703/125000)⟩, ⟨124, true, (629759/1000000)⟩, ⟨89, true, (573083/1000000)⟩, ⟨58, true, (556099/1000000)⟩, ⟨15, true, (111219/250000)⟩, ⟨49, true, (311197/500000)⟩, ⟨47, true, (4757/10000)⟩, ⟨14, true, (287083/500000)⟩, ⟨13, true, (48459/100000)⟩, ⟨178, true, (10283/50000)⟩, ⟨167, true, (93659/500000)⟩, ⟨137, true, (18299/62500)⟩, ⟨127, true, (69913/250000)⟩, ⟨17, true, (64719/250000)⟩, ⟨47, false, (304121/500000)⟩, ⟨27, true, (25537/200000)⟩, ⟨368, true, (26191/250000)⟩, ⟨356, false, (9141/20000)⟩, ⟨69, true, (30723/125000)⟩, ⟨67, true, (157819/1000000)⟩, ⟨16, true, (47353/200000)⟩, ⟨689, true, (51157/250000)⟩, ⟨679, true, (76611/500000)⟩, ⟨467, true, (224881/1000000)⟩, ⟨346, false, (390911/1000000)⟩, ⟨578, true, (27881/200000)⟩, ⟨267, true, (112307/1000000)⟩, ⟨169, true, (1662/15625)⟩, ⟨268, true, (82479/500000)⟩, ⟨468, true, (24599/200000)⟩, ⟨345, false, (110361/250000)⟩, ⟨134, false, (617703/1000000)⟩, ⟨345, true, (15013/100000)⟩, ⟨234, true, (89431/500000)⟩, ⟨234, false, (67759/125000)⟩, ⟨359, true, (114831/250000)⟩, ⟨259, true, (239639/500000)⟩, ⟨249, true, (666151/1000000)⟩, ⟨245, true, (521261/1000000)⟩, ⟨239, true, (107971/200000)⟩, ⟨123, true, (499507/1000000)⟩, ⟨235, true, (549477/1000000)⟩, ⟨45, true, (67157/125000)⟩, ⟨789, true, (65793/500000)⟩, ⟨356, true, (69723/250000)⟩, ⟨126, true, (114461/500000)⟩, ⟨149, true, (144787/1000000)⟩, ⟨358, true, (15189/125000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 47, 49, 52, 53, 54, 55, 60, 62, 73, 74, 77, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 72, [71, 69, 14], ⟨156, true, (186659/500000)⟩⟩, ⟨.polynomial 73, [72, 30, 14], ⟨158, true, (87613/200000)⟩⟩, ⟨.polynomial 74, [71, 70, 28], ⟨569, true, (169611/500000)⟩⟩, ⟨.polynomial 113, [91, 83, 89, 12, 67], ⟨29, true, (48497/500000)⟩⟩, ⟨.polynomial 6, [48, 79, 83, 81, 42], ⟨138, true, (80903/500000)⟩⟩, ⟨.polynomial 75, [84, 44, 48, 56, 66], ⟨389, true, (72451/500000)⟩⟩, ⟨.polynomial 98, [42, 1, 81, 7, 41], ⟨358, true, (123637/1000000)⟩⟩, ⟨.polynomial 7, [90, 80, 53, 82, 41], ⟨48, true, (174349/1000000)⟩⟩]
def state87 : List Endpoint := [⟨48, true, (174349/1000000)⟩, ⟨358, true, (123637/1000000)⟩, ⟨389, true, (72451/500000)⟩, ⟨138, true, (80903/500000)⟩, ⟨29, true, (48497/500000)⟩, ⟨569, true, (169611/500000)⟩, ⟨158, true, (87613/200000)⟩, ⟨156, true, (186659/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 76, [45, 81, 50, 83, 42], ⟨248, true, (18437/125000)⟩⟩, ⟨.polynomial 77, [55, 80, 90, 9, 72], ⟨457, true, (32679/250000)⟩⟩, ⟨.polynomial 78, [91, 8, 17, 81, 73], ⟨578, true, (141217/1000000)⟩⟩, ⟨.polynomial 116, [97, 61, 91, 16, 75], ⟨129, true, (47929/500000)⟩⟩, ⟨.polynomial 100, [24, 79, 92, 27, 66], ⟨139, true, (77121/500000)⟩⟩, ⟨.polynomial 114, [18, 87, 62, 90, 73], ⟨146, true, (244641/1000000)⟩⟩, ⟨.polynomial 79, [23, 81, 94, 86, 67], ⟨149, true, (73031/500000)⟩⟩, ⟨.polynomial 80, [95, 62, 21, 82, 68], ⟨189, true, (143873/1000000)⟩⟩]
def state88 : List Endpoint := [⟨189, true, (143873/1000000)⟩, ⟨149, true, (73031/500000)⟩, ⟨146, true, (244641/1000000)⟩, ⟨139, true, (77121/500000)⟩, ⟨129, true, (47929/500000)⟩, ⟨578, true, (141217/1000000)⟩, ⟨457, true, (32679/250000)⟩, ⟨248, true, (18437/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 15, [61, 98, 64, 104, 94, 99, 81], ⟨236, true, (178397/1000000)⟩⟩, ⟨.polynomial 16, [20, 99, 16, 105, 95, 28, 82], ⟨126, true, (28773/125000)⟩⟩, ⟨.polynomial 17, [96, 27, 15, 106, 58, 100, 83], ⟨269, true, (113899/500000)⟩⟩, ⟨.polynomial 18, [20, 101, 18, 102, 93, 65, 83], ⟨356, true, (8751/31250)⟩⟩, ⟨.polynomial 81, [94, 29, 51, 103, 7, 102, 84], ⟨369, true, (68607/500000)⟩⟩, ⟨.polynomial 82, [88, 67, 93, 29, 6, 102, 83], ⟨147, true, (160257/1000000)⟩⟩, ⟨.polynomial 19, [105, 100, 98, 109, 104, 67, 81], ⟨36, true, (155231/1000000)⟩⟩, ⟨.polynomial 83, [105, 25, 56, 110, 15, 101, 82], ⟨68, true, (124501/1000000)⟩⟩]
def state89 : List Endpoint := [⟨68, true, (124501/1000000)⟩, ⟨36, true, (155231/1000000)⟩, ⟨147, true, (160257/1000000)⟩, ⟨369, true, (68607/500000)⟩, ⟨356, true, (8751/31250)⟩, ⟨269, true, (113899/500000)⟩, ⟨126, true, (28773/125000)⟩, ⟨236, true, (178397/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 84, [98, 26, 44, 27, 19, 102, 85], ⟨168, true, (152817/1000000)⟩⟩, ⟨.polynomial 24, [113, 99, 107, 69, 110, 102, 91], ⟨246, true, (156883/1000000)⟩⟩, ⟨.polynomial 25, [113, 100, 104, 38, 111, 27, 86], ⟨56, true, (173179/1000000)⟩⟩, ⟨.polynomial 26, [73, 101, 0, 104, 109, 28, 93], ⟨456, true, (136601/500000)⟩⟩, ⟨.polynomial 103, [2, 15, 9, 105, 69, 102, 88], ⟨469, true, (14301/50000)⟩⟩, ⟨.polynomial 117, [33, 99, 101, 32, 70, 100, 85], ⟨279, true, (55021/200000)⟩⟩, ⟨.polynomial 33, [118, 101, 35, 111, 116, 20, 94], ⟨257, true, (114083/1000000)⟩⟩, ⟨.polynomial 104, [114, 102, 108, 112, 43, 21, 95], ⟨357, true, (17513/100000)⟩⟩]
def state90 : List Endpoint := [⟨357, true, (17513/100000)⟩, ⟨257, true, (114083/1000000)⟩, ⟨279, true, (55021/200000)⟩, ⟨469, true, (14301/50000)⟩, ⟨456, true, (136601/500000)⟩, ⟨56, true, (173179/1000000)⟩, ⟨246, true, (156883/1000000)⟩, ⟨168, true, (152817/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 35, [78, 99, 40, 104, 43, 100, 88], ⟨79, true, (130069/500000)⟩⟩, ⟨.polynomial 105, [106, 0, 40, 105, 25, 101, 98], ⟨789, true, (133513/1000000)⟩⟩, ⟨.polynomial 37, [70, 101, 35, 106, 111, 102, 90], ⟨379, true, (3857/20000)⟩⟩, ⟨.polynomial 38, [117, 8, 7], ⟨45, true, (539381/1000000)⟩⟩, ⟨.polynomial 39, [118, 60, 22], ⟨14, true, (287203/500000)⟩⟩, ⟨.polynomial 41, [119, 59, 8], ⟨49, true, (156201/250000)⟩⟩, ⟨.polynomial 44, [119, 5, 106], ⟨59, true, (223069/500000)⟩⟩, ⟨.polynomial 45, [22, 117, 19], ⟨235, true, (551429/1000000)⟩⟩]
def state91 : List Endpoint := [⟨235, true, (551429/1000000)⟩, ⟨59, true, (223069/500000)⟩, ⟨49, true, (156201/250000)⟩, ⟨14, true, (287203/500000)⟩, ⟨45, true, (539381/1000000)⟩, ⟨379, true, (3857/20000)⟩, ⟨789, true, (133513/1000000)⟩, ⟨79, true, (130069/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨235, true, (551429/1000000)⟩, ⟨59, true, (223069/500000)⟩, ⟨49, true, (156201/250000)⟩, ⟨14, true, (287203/500000)⟩, ⟨45, true, (539381/1000000)⟩, ⟨379, true, (3857/20000)⟩, ⟨789, true, (133513/1000000)⟩, ⟨357, true, (17513/100000)⟩, ⟨257, true, (114083/1000000)⟩, ⟨279, true, (55021/200000)⟩, ⟨469, true, (14301/50000)⟩, ⟨456, true, (136601/500000)⟩, ⟨246, true, (156883/1000000)⟩, ⟨168, true, (152817/1000000)⟩, ⟨68, true, (124501/1000000)⟩, ⟨36, true, (155231/1000000)⟩, ⟨147, true, (160257/1000000)⟩, ⟨369, true, (68607/500000)⟩, ⟨356, true, (8751/31250)⟩, ⟨269, true, (113899/500000)⟩, ⟨126, true, (28773/125000)⟩, ⟨236, true, (178397/1000000)⟩, ⟨189, true, (143873/1000000)⟩, ⟨149, true, (73031/500000)⟩, ⟨146, true, (244641/1000000)⟩, ⟨139, true, (77121/500000)⟩, ⟨129, true, (47929/500000)⟩, ⟨578, true, (141217/1000000)⟩, ⟨457, true, (32679/250000)⟩, ⟨248, true, (18437/125000)⟩, ⟨358, true, (123637/1000000)⟩, ⟨389, true, (72451/500000)⟩, ⟨138, true, (80903/500000)⟩, ⟨29, true, (48497/500000)⟩, ⟨156, true, (186659/500000)⟩, ⟨258, true, (103791/200000)⟩, ⟨15, true, (111219/250000)⟩, ⟨47, true, (4757/10000)⟩, ⟨178, true, (10283/50000)⟩, ⟨137, true, (18299/62500)⟩, ⟨127, true, (69913/250000)⟩, ⟨17, true, (64719/250000)⟩, ⟨47, false, (304121/500000)⟩, ⟨27, true, (25537/200000)⟩, ⟨356, false, (9141/20000)⟩, ⟨67, true, (157819/1000000)⟩, ⟨16, true, (47353/200000)⟩, ⟨689, true, (51157/250000)⟩, ⟨467, true, (224881/1000000)⟩, ⟨346, false, (390911/1000000)⟩, ⟨267, true, (112307/1000000)⟩, ⟨268, true, (82479/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 39, 42, 48, 50, 53, 55, 56, 57, 58, 59, 61, 63, 64, 65, 67, 68, 70, 72, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 110, [21, 20, 74], ⟨123, true, (501581/1000000)⟩⟩, ⟨.polynomial 110, [61, 21, 75], ⟨236, false, (165667/500000)⟩⟩, ⟨.polynomial 115, [23, 21, 19], ⟨239, true, (543409/1000000)⟩⟩, ⟨.polynomial 46, [15, 81, 14], ⟨245, true, (104617/200000)⟩⟩, ⟨.polynomial 88, [16, 24, 28], ⟨124, true, (157927/250000)⟩⟩, ⟨.polynomial 47, [17, 55, 53], ⟨247, true, (494071/1000000)⟩⟩, ⟨.polynomial 89, [18, 25, 16], ⟨249, true, (670701/1000000)⟩⟩, ⟨.polynomial 48, [15, 47, 78], ⟨125, true, (97347/200000)⟩⟩]
def state92 : List Endpoint := [⟨125, true, (97347/200000)⟩, ⟨249, true, (670701/1000000)⟩, ⟨247, true, (494071/1000000)⟩, ⟨124, true, (157927/250000)⟩, ⟨245, true, (104617/200000)⟩, ⟨239, true, (543409/1000000)⟩, ⟨236, false, (165667/500000)⟩, ⟨123, true, (501581/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 50, [16, 17, 76], ⟨259, true, (120547/250000)⟩⟩, ⟨.polynomial 90, [29, 60, 22], ⟨128, true, (547959/1000000)⟩⟩, ⟨.polynomial 51, [61, 29, 57], ⟨289, true, (74673/125000)⟩⟩, ⟨.polynomial 111, [18, 50, 82], ⟨135, true, (280457/500000)⟩⟩, ⟨.polynomial 52, [19, 17, 80], ⟨359, true, (23049/50000)⟩⟩, ⟨.polynomial 53, [41, 29, 84], ⟨145, true, (383973/1000000)⟩⟩, ⟨.polynomial 55, [85, 41, 52], ⟨158, true, (439877/1000000)⟩⟩, ⟨.polynomial 112, [13, 64], ⟨234, false, (268123/500000)⟩⟩]
def state93 : List Endpoint := [⟨234, false, (268123/500000)⟩, ⟨158, true, (439877/1000000)⟩, ⟨145, true, (383973/1000000)⟩, ⟨359, true, (23049/50000)⟩, ⟨135, true, (280457/500000)⟩, ⟨289, true, (74673/125000)⟩, ⟨128, true, (547959/1000000)⟩, ⟨259, true, (120547/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 57, [16, 75], ⟨234, true, (179497/1000000)⟩⟩, ⟨.polynomial 106, [28, 61], ⟨345, true, (75571/500000)⟩⟩, ⟨.polynomial 93, [6], ⟨345, false, (219543/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [83, 43, 65, 101, 103, 48, 9], ⟨268, true, (41619/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [62, 68, 65, 102, 100, 43, 87], ⟨169, true, (106767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 92, 62, 102, 106, 99, 41], ⟨267, true, (56243/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 93, 63, 103, 105, 4, 99], ⟨347, true, (106229/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [86, 94, 64, 104, 27, 9], ⟨457, true, (131159/1000000)⟩⟩]
def state94 : List Endpoint := [⟨457, true, (131159/1000000)⟩, ⟨347, true, (106229/500000)⟩, ⟨267, true, (56243/500000)⟩, ⟨169, true, (106767/1000000)⟩, ⟨268, true, (41619/250000)⟩, ⟨345, false, (219543/500000)⟩, ⟨345, true, (75571/500000)⟩, ⟨234, true, (179497/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [84, 98, 44, 45, 19, 101], ⟨146, true, (245773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [85, 99, 45, 46, 19, 2, 41], ⟨467, true, (113023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [86, 100, 46, 47, 61, 56, 11], ⟨568, true, (133001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 101, 47, 48, 36, 32, 94], ⟨679, true, (15399/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 102, 48, 49, 17, 59, 50], ⟨689, true, (208673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [88, 40, 107, 41, 115, 32, 65], ⟨16, true, (23789/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [89, 41, 108, 42, 73, 67, 111], ⟨67, true, (79157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [90, 42, 109, 43, 64, 33, 32], ⟨69, true, (247517/1000000)⟩⟩]
def state95 : List Endpoint := [⟨69, true, (247517/1000000)⟩, ⟨67, true, (79157/500000)⟩, ⟨16, true, (23789/100000)⟩, ⟨689, true, (208673/1000000)⟩, ⟨679, true, (15399/100000)⟩, ⟨568, true, (133001/500000)⟩, ⟨467, true, (113023/500000)⟩, ⟨146, true, (245773/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨69, true, (247517/1000000)⟩, ⟨67, true, (79157/500000)⟩, ⟨16, true, (23789/100000)⟩, ⟨689, true, (208673/1000000)⟩, ⟨679, true, (15399/100000)⟩, ⟨568, true, (133001/500000)⟩, ⟨467, true, (113023/500000)⟩, ⟨146, true, (245773/1000000)⟩, ⟨457, true, (131159/1000000)⟩, ⟨267, true, (56243/500000)⟩, ⟨169, true, (106767/1000000)⟩, ⟨268, true, (41619/250000)⟩, ⟨345, false, (219543/500000)⟩, ⟨345, true, (75571/500000)⟩, ⟨234, true, (179497/1000000)⟩, ⟨234, false, (268123/500000)⟩, ⟨359, true, (23049/50000)⟩, ⟨135, true, (280457/500000)⟩, ⟨259, true, (120547/250000)⟩, ⟨125, true, (97347/200000)⟩, ⟨249, true, (670701/1000000)⟩, ⟨124, true, (157927/250000)⟩, ⟨245, true, (104617/200000)⟩, ⟨239, true, (543409/1000000)⟩, ⟨123, true, (501581/1000000)⟩, ⟨235, true, (551429/1000000)⟩, ⟨14, true, (287203/500000)⟩, ⟨45, true, (539381/1000000)⟩, ⟨789, true, (133513/1000000)⟩, ⟨357, true, (17513/100000)⟩, ⟨257, true, (114083/1000000)⟩, ⟨469, true, (14301/50000)⟩, ⟨456, true, (136601/500000)⟩, ⟨246, true, (156883/1000000)⟩, ⟨68, true, (124501/1000000)⟩, ⟨36, true, (155231/1000000)⟩, ⟨147, true, (160257/1000000)⟩, ⟨356, true, (8751/31250)⟩, ⟨126, true, (28773/125000)⟩, ⟨149, true, (73031/500000)⟩, ⟨139, true, (77121/500000)⟩, ⟨129, true, (47929/500000)⟩, ⟨358, true, (123637/1000000)⟩, ⟨138, true, (80903/500000)⟩, ⟨156, true, (186659/500000)⟩, ⟨15, true, (111219/250000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨124, false, (436003094217/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 27, 28, 29, 31, 32, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 52, 55, 57, 58, 62, 64, 66, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [53, 32, 72, 33, 55, 13], ⟨356, false, (45643/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 8, 39, 34, 74, 70, 44], ⟨368, true, (52689/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [52, 67, 38, 10, 84, 83, 82], ⟨27, true, (25563/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [53, 68, 39, 11, 62, 61], ⟨47, false, (608143/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [53, 66, 70, 12, 30, 49, 78], ⟨17, true, (25997/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [54, 67, 71, 13, 26, 24, 46], ⟨127, true, (17597/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [55, 68, 72, 14, 77, 23, 46], ⟨137, true, (146857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [56, 69, 73, 15, 14, 51, 17], ⟨167, true, (188031/1000000)⟩⟩]
def state96 : List Endpoint := [⟨167, true, (188031/1000000)⟩, ⟨137, true, (146857/500000)⟩, ⟨127, true, (17597/62500)⟩, ⟨17, true, (25997/100000)⟩, ⟨47, false, (608143/1000000)⟩, ⟨27, true, (25563/200000)⟩, ⟨368, true, (52689/500000)⟩, ⟨356, false, (45643/100000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 60, [43, 10, 76], ⟨13, true, (486121/1000000)⟩⟩, ⟨.polynomial 61, [85, 11, 16], ⟨14, true, (576663/1000000)⟩⟩, ⟨.polynomial 94, [86, 11, 16], ⟨47, true, (5967/12500)⟩⟩, ⟨.polynomial 62, [87, 11, 42], ⟨49, true, (626537/1000000)⟩⟩, ⟨.polynomial 1, [87, 7, 77], ⟨15, true, (44597/100000)⟩⟩, ⟨.polynomial 64, [47, 13, 16], ⟨89, true, (580691/1000000)⟩⟩, ⟨.polynomial 96, [47, 52, 21], ⟨124, true, (15821/25000)⟩⟩, ⟨.polynomial 67, [48, 24, 21], ⟨247, true, (99083/200000)⟩⟩]
def state97 : List Endpoint := [⟨247, true, (99083/200000)⟩, ⟨124, true, (15821/25000)⟩, ⟨89, true, (580691/1000000)⟩, ⟨15, true, (44597/100000)⟩, ⟨49, true, (626537/1000000)⟩, ⟨47, true, (5967/12500)⟩, ⟨14, true, (576663/1000000)⟩, ⟨13, true, (486121/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 68, [46, 10, 81], ⟨125, true, (97727/200000)⟩⟩, ⟨.polynomial 69, [89, 28, 22], ⟨258, true, (262739/500000)⟩⟩, ⟨.polynomial 107, [47, 11, 83], ⟨135, true, (140461/250000)⟩⟩, ⟨.polynomial 70, [27, 55, 84], ⟨145, true, (12013/31250)⟩⟩, ⟨.polynomial 72, [85, 83, 12], ⟨156, true, (374031/1000000)⟩⟩, ⟨.polynomial 74, [84, 83, 25], ⟨569, true, (33999/100000)⟩⟩, ⟨.polynomial 113, [104, 96, 102, 10, 80], ⟨29, true, (48753/500000)⟩⟩, ⟨.polynomial 6, [47, 92, 96, 94, 38], ⟨138, true, (40981/250000)⟩⟩]
def state98 : List Endpoint := [⟨138, true, (40981/250000)⟩, ⟨29, true, (48753/500000)⟩, ⟨569, true, (33999/100000)⟩, ⟨156, true, (374031/1000000)⟩, ⟨145, true, (12013/31250)⟩, ⟨135, true, (140461/250000)⟩, ⟨258, true, (262739/500000)⟩, ⟨125, true, (97727/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 75, [97, 40, 47, 66, 79], ⟨389, true, (14723/100000)⟩⟩, ⟨.polynomial 76, [39, 92, 47, 94, 37], ⟨248, true, (148809/1000000)⟩⟩, ⟨.polynomial 77, [53, 91, 101, 6, 83], ⟨457, true, (65611/500000)⟩⟩, ⟨.polynomial 116, [107, 66, 101, 12, 85], ⟨129, true, (96397/1000000)⟩⟩, ⟨.polynomial 100, [19, 89, 102, 21, 76], ⟨139, true, (15473/100000)⟩⟩, ⟨.polynomial 114, [14, 97, 67, 100, 83], ⟨146, true, (122967/500000)⟩⟩, ⟨.polynomial 79, [18, 91, 104, 96, 77], ⟨149, true, (36727/250000)⟩⟩, ⟨.polynomial 80, [105, 59, 17, 92, 78], ⟨189, true, (145819/1000000)⟩⟩]
def state99 : List Endpoint := [⟨189, true, (145819/1000000)⟩, ⟨149, true, (36727/250000)⟩, ⟨146, true, (122967/500000)⟩, ⟨139, true, (15473/100000)⟩, ⟨129, true, (96397/1000000)⟩, ⟨457, true, (65611/500000)⟩, ⟨248, true, (148809/1000000)⟩, ⟨389, true, (14723/100000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨189, true, (145819/1000000)⟩, ⟨149, true, (36727/250000)⟩, ⟨146, true, (122967/500000)⟩, ⟨139, true, (15473/100000)⟩, ⟨129, true, (96397/1000000)⟩, ⟨457, true, (65611/500000)⟩, ⟨248, true, (148809/1000000)⟩, ⟨389, true, (14723/100000)⟩, ⟨138, true, (40981/250000)⟩, ⟨29, true, (48753/500000)⟩, ⟨569, true, (33999/100000)⟩, ⟨156, true, (374031/1000000)⟩, ⟨135, true, (140461/250000)⟩, ⟨258, true, (262739/500000)⟩, ⟨125, true, (97727/200000)⟩, ⟨247, true, (99083/200000)⟩, ⟨124, true, (15821/25000)⟩, ⟨15, true, (44597/100000)⟩, ⟨49, true, (626537/1000000)⟩, ⟨47, true, (5967/12500)⟩, ⟨14, true, (576663/1000000)⟩, ⟨13, true, (486121/1000000)⟩, ⟨137, true, (146857/500000)⟩, ⟨127, true, (17597/62500)⟩, ⟨17, true, (25997/100000)⟩, ⟨47, false, (608143/1000000)⟩, ⟨27, true, (25563/200000)⟩, ⟨368, true, (52689/500000)⟩, ⟨356, false, (45643/100000)⟩, ⟨69, true, (247517/1000000)⟩, ⟨67, true, (79157/500000)⟩, ⟨16, true, (23789/100000)⟩, ⟨689, true, (208673/1000000)⟩, ⟨467, true, (113023/500000)⟩, ⟨267, true, (56243/500000)⟩, ⟨169, true, (106767/1000000)⟩, ⟨268, true, (41619/250000)⟩, ⟨345, true, (75571/500000)⟩, ⟨259, true, (120547/250000)⟩, ⟨249, true, (670701/1000000)⟩, ⟨123, true, (501581/1000000)⟩, ⟨235, true, (551429/1000000)⟩, ⟨45, true, (539381/1000000)⟩, ⟨356, true, (8751/31250)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 42, 43, 45, 50, 52, 56, 57, 59, 69, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 15, [41, 72, 43, 78, 68, 73, 56], ⟨236, true, (178927/1000000)⟩⟩, ⟨.polynomial 16, [15, 73, 12, 79, 69, 21, 57], ⟨126, true, (115517/500000)⟩⟩, ⟨.polynomial 17, [70, 20, 12, 80, 40, 74, 58], ⟨269, true, (3577/15625)⟩⟩, ⟨.polynomial 18, [15, 75, 14, 76, 67, 45, 58], ⟨356, true, (351/1250)⟩⟩, ⟨.polynomial 81, [68, 22, 39, 77, 7, 76, 59], ⟨369, true, (137941/1000000)⟩⟩, ⟨.polynomial 82, [63, 47, 68, 22, 6, 76, 58], ⟨147, true, (32167/200000)⟩⟩, ⟨.polynomial 19, [79, 74, 72, 83, 78, 47, 56], ⟨36, true, (77747/500000)⟩⟩, ⟨.polynomial 84, [71, 20, 34, 21, 15, 75, 59], ⟨168, true, (77327/500000)⟩⟩]
def state100 : List Endpoint := [⟨168, true, (77327/500000)⟩, ⟨36, true, (77747/500000)⟩, ⟨147, true, (32167/200000)⟩, ⟨369, true, (137941/1000000)⟩, ⟨356, true, (351/1250)⟩, ⟨269, true, (3577/15625)⟩, ⟨126, true, (115517/500000)⟩, ⟨236, true, (178927/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 24, [86, 72, 80, 48, 83, 75, 65], ⟨246, true, (78589/500000)⟩⟩, ⟨.polynomial 25, [86, 73, 77, 30, 84, 21, 60], ⟨56, true, (173659/1000000)⟩⟩, ⟨.polynomial 26, [52, 74, 0, 77, 82, 22, 67], ⟨456, true, (68523/250000)⟩⟩, ⟨.polynomial 103, [2, 14, 8, 78, 50, 75, 62], ⟨469, true, (287619/1000000)⟩⟩, ⟨.polynomial 117, [27, 73, 75, 26, 51, 74, 60], ⟨279, true, (138297/500000)⟩⟩, ⟨.polynomial 33, [91, 75, 29, 84, 89, 18, 68], ⟨257, true, (114527/1000000)⟩⟩, ⟨.polynomial 104, [87, 76, 81, 85, 35, 19, 69], ⟨357, true, (175723/1000000)⟩⟩, ⟨.polynomial 35, [57, 73, 32, 78, 35, 74, 63], ⟨79, true, (261093/1000000)⟩⟩]
def state101 : List Endpoint := [⟨79, true, (261093/1000000)⟩, ⟨357, true, (175723/1000000)⟩, ⟨257, true, (114527/1000000)⟩, ⟨279, true, (138297/500000)⟩, ⟨469, true, (287619/1000000)⟩, ⟨456, true, (68523/250000)⟩, ⟨56, true, (173659/1000000)⟩, ⟨246, true, (78589/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 37, [53, 74, 28, 79, 83, 75, 64], ⟨379, true, (12083/62500)⟩⟩, ⟨.polynomial 38, [89, 7, 6], ⟨45, true, (540751/1000000)⟩⟩, ⟨.polynomial 39, [90, 49, 20], ⟨14, true, (72103/125000)⟩⟩, ⟨.polynomial 41, [91, 48, 7], ⟨49, true, (78517/125000)⟩⟩, ⟨.polynomial 44, [91, 4, 79], ⟨59, true, (447093/1000000)⟩⟩, ⟨.polynomial 45, [20, 89, 17], ⟨235, true, (552727/1000000)⟩⟩, ⟨.polynomial 110, [21, 20, 86], ⟨123, true, (502961/1000000)⟩⟩, ⟨.polynomial 88, [14, 21, 25], ⟨124, true, (317073/500000)⟩⟩]
def state102 : List Endpoint := [⟨124, true, (317073/500000)⟩, ⟨123, true, (502961/1000000)⟩, ⟨235, true, (552727/1000000)⟩, ⟨59, true, (447093/1000000)⟩, ⟨49, true, (78517/125000)⟩, ⟨14, true, (72103/125000)⟩, ⟨45, true, (540751/1000000)⟩, ⟨379, true, (12083/62500)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 47, [15, 58, 57], ⟨247, true, (49571/100000)⟩⟩, ⟨.polynomial 89, [16, 22, 13], ⟨249, true, (26949/40000)⟩⟩, ⟨.polynomial 48, [12, 49, 88], ⟨125, true, (489079/1000000)⟩⟩, ⟨.polynomial 50, [13, 14, 86], ⟨259, true, (484121/1000000)⟩⟩, ⟨.polynomial 90, [26, 64, 20], ⟨128, true, (138041/250000)⟩⟩, ⟨.polynomial 51, [65, 26, 61], ⟨289, true, (604077/1000000)⟩⟩, ⟨.polynomial 111, [15, 52, 92], ⟨135, true, (562437/1000000)⟩⟩, ⟨.polynomial 53, [36, 25, 93], ⟨145, true, (385057/1000000)⟩⟩]
def state103 : List Endpoint := [⟨145, true, (385057/1000000)⟩, ⟨135, true, (562437/1000000)⟩, ⟨289, true, (604077/1000000)⟩, ⟨128, true, (138041/250000)⟩, ⟨259, true, (484121/1000000)⟩, ⟨125, true, (489079/1000000)⟩, ⟨249, true, (26949/40000)⟩, ⟨247, true, (49571/100000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 106, [21, 60], ⟨345, true, (759/5000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [88, 35, 64, 105, 107, 39, 4], ⟨268, true, (83747/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,5, false⟩, [59, 67, 64, 106, 90, 105], ⟨56, false, (78447/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [60, 68, 65, 107, 105, 36, 93], ⟨169, true, (107033/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [90, 98, 60, 107, 111, 104, 34], ⟨267, true, (112607/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [91, 99, 61, 108, 110, 4, 104], ⟨347, true, (212929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [92, 100, 62, 109, 20, 6], ⟨457, true, (131507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [90, 103, 37, 38, 15, 106], ⟨146, true, (49339/200000)⟩⟩]
def state104 : List Endpoint := [⟨146, true, (49339/200000)⟩, ⟨457, true, (131507/1000000)⟩, ⟨347, true, (212929/1000000)⟩, ⟨267, true, (112607/1000000)⟩, ⟨169, true, (107033/1000000)⟩, ⟨56, false, (78447/250000)⟩, ⟨268, true, (83747/500000)⟩, ⟨345, true, (759/5000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨146, true, (49339/200000)⟩, ⟨457, true, (131507/1000000)⟩, ⟨347, true, (212929/1000000)⟩, ⟨267, true, (112607/1000000)⟩, ⟨169, true, (107033/1000000)⟩, ⟨56, false, (78447/250000)⟩, ⟨268, true, (83747/500000)⟩, ⟨345, true, (759/5000)⟩, ⟨135, true, (562437/1000000)⟩, ⟨289, true, (604077/1000000)⟩, ⟨259, true, (484121/1000000)⟩, ⟨125, true, (489079/1000000)⟩, ⟨249, true, (26949/40000)⟩, ⟨247, true, (49571/100000)⟩, ⟨124, true, (317073/500000)⟩, ⟨123, true, (502961/1000000)⟩, ⟨235, true, (552727/1000000)⟩, ⟨59, true, (447093/1000000)⟩, ⟨49, true, (78517/125000)⟩, ⟨14, true, (72103/125000)⟩, ⟨45, true, (540751/1000000)⟩, ⟨379, true, (12083/62500)⟩, ⟨357, true, (175723/1000000)⟩, ⟨257, true, (114527/1000000)⟩, ⟨279, true, (138297/500000)⟩, ⟨469, true, (287619/1000000)⟩, ⟨456, true, (68523/250000)⟩, ⟨246, true, (78589/500000)⟩, ⟨36, true, (77747/500000)⟩, ⟨147, true, (32167/200000)⟩, ⟨369, true, (137941/1000000)⟩, ⟨356, true, (351/1250)⟩, ⟨126, true, (115517/500000)⟩, ⟨236, true, (178927/1000000)⟩, ⟨189, true, (145819/1000000)⟩, ⟨139, true, (15473/100000)⟩, ⟨129, true, (96397/1000000)⟩, ⟨389, true, (14723/100000)⟩, ⟨29, true, (48753/500000)⟩, ⟨156, true, (374031/1000000)⟩, ⟨15, true, (44597/100000)⟩, ⟨47, true, (5967/12500)⟩, ⟨27, true, (25563/200000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 38, 39, 40, 43, 44, 47, 49, 51, 57, 59, 66, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [50, 63, 32, 33, 13, 2, 29], ⟨467, true, (45361/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 64, 33, 34, 25, 22, 58], ⟨679, true, (309/2000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [52, 65, 34, 35, 11, 39, 36], ⟨689, true, (21143/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 29, 70, 30, 77, 22, 43], ⟨16, true, (47723/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [53, 30, 71, 31, 46, 45, 74], ⟨67, true, (79317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [54, 31, 72, 32, 43, 23, 22], ⟨69, true, (248659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [55, 32, 73, 33, 57, 13], ⟨356, false, (456021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 68, 36, 8, 83, 82, 81], ⟨27, true, (1279/10000)⟩⟩]
def state105 : List Endpoint := [⟨27, true, (1279/10000)⟩, ⟨356, false, (456021/1000000)⟩, ⟨69, true, (248659/1000000)⟩, ⟨67, true, (79317/500000)⟩, ⟨16, true, (47723/200000)⟩, ⟨689, true, (21143/100000)⟩, ⟨679, true, (309/2000)⟩, ⟨467, true, (45361/200000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [54, 66, 70, 9, 27, 48, 77], ⟨17, true, (260673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [55, 67, 71, 10, 23, 20, 45], ⟨127, true, (282833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [56, 68, 72, 11, 76, 18, 45], ⟨137, true, (294311/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [57, 69, 73, 12, 76, 42, 41], ⟨367, true, (2692/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [58, 70, 74, 13, 12, 51, 16], ⟨167, true, (94259/500000)⟩⟩, ⟨.polynomial 60, [41, 9, 76], ⟨13, true, (487109/1000000)⟩⟩, ⟨.polynomial 61, [85, 10, 14], ⟨14, true, (57831/100000)⟩⟩, ⟨.polynomial 94, [86, 10, 14], ⟨47, true, (478439/1000000)⟩⟩]
def state106 : List Endpoint := [⟨47, true, (478439/1000000)⟩, ⟨14, true, (57831/100000)⟩, ⟨13, true, (487109/1000000)⟩, ⟨167, true, (94259/500000)⟩, ⟨367, true, (2692/15625)⟩, ⟨137, true, (294311/1000000)⟩, ⟨127, true, (282833/1000000)⟩, ⟨17, true, (260673/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 62, [87, 10, 41], ⟨49, true, (314639/500000)⟩⟩, ⟨.polynomial 1, [87, 8, 78], ⟨15, true, (446673/1000000)⟩⟩, ⟨.polynomial 96, [45, 50, 18], ⟨124, true, (634907/1000000)⟩⟩, ⟨.polynomial 67, [46, 22, 18], ⟨247, true, (49659/100000)⟩⟩, ⟨.polynomial 68, [43, 10, 81], ⟨125, true, (12259/25000)⟩⟩, ⟨.polynomial 107, [43, 10, 82], ⟨135, true, (281517/500000)⟩⟩, ⟨.polynomial 70, [23, 51, 83], ⟨145, true, (192671/500000)⟩⟩, ⟨.polynomial 72, [84, 82, 10], ⟨156, true, (187259/500000)⟩⟩]
def state107 : List Endpoint := [⟨156, true, (187259/500000)⟩, ⟨145, true, (192671/500000)⟩, ⟨135, true, (281517/500000)⟩, ⟨125, true, (12259/25000)⟩, ⟨247, true, (49659/100000)⟩, ⟨124, true, (634907/1000000)⟩, ⟨15, true, (446673/1000000)⟩, ⟨49, true, (314639/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨156, true, (187259/500000)⟩, ⟨145, true, (192671/500000)⟩, ⟨135, true, (281517/500000)⟩, ⟨125, true, (12259/25000)⟩, ⟨247, true, (49659/100000)⟩, ⟨124, true, (634907/1000000)⟩, ⟨15, true, (446673/1000000)⟩, ⟨49, true, (314639/500000)⟩, ⟨47, true, (478439/1000000)⟩, ⟨14, true, (57831/100000)⟩, ⟨13, true, (487109/1000000)⟩, ⟨367, true, (2692/15625)⟩, ⟨137, true, (294311/1000000)⟩, ⟨17, true, (260673/1000000)⟩, ⟨27, true, (1279/10000)⟩, ⟨356, false, (456021/1000000)⟩, ⟨69, true, (248659/1000000)⟩, ⟨16, true, (47723/200000)⟩, ⟨689, true, (21143/100000)⟩, ⟨679, true, (309/2000)⟩, ⟨467, true, (45361/200000)⟩, ⟨267, true, (112607/1000000)⟩, ⟨56, false, (78447/250000)⟩, ⟨268, true, (83747/500000)⟩, ⟨345, true, (759/5000)⟩, ⟨259, true, (484121/1000000)⟩, ⟨249, true, (26949/40000)⟩, ⟨123, true, (502961/1000000)⟩, ⟨235, true, (552727/1000000)⟩, ⟨45, true, (540751/1000000)⟩, ⟨246, true, (78589/500000)⟩, ⟨356, true, (351/1250)⟩, ⟨126, true, (115517/500000)⟩, ⟨26, false, (10681/50000)⟩, ⟨79, false, (911/2000)⟩, ⟨17, false, (93743/200000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 27, 29, 30, 31, 34, 36, 39, 40, 44, 51, 55, 56, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 74, [48, 47, 19], ⟨569, true, (681/2000)⟩⟩, ⟨.polynomial 77, [30, 51, 60, 2, 43], ⟨457, true, (32887/250000)⟩⟩, ⟨.polynomial 100, [12, 48, 60, 14, 37], ⟨139, true, (31009/200000)⟩⟩, ⟨.polynomial 114, [8, 55, 35, 58, 43], ⟨146, true, (61701/250000)⟩⟩, ⟨.polynomial 79, [11, 50, 62, 55, 38], ⟨149, true, (36867/250000)⟩⟩, ⟨.polynomial 15, [33, 65, 36, 70, 61, 66, 49], ⟨236, true, (89641/500000)⟩⟩, ⟨.polynomial 17, [44, 50, 62, 13, 31, 66, 5], ⟨24, false, (402497/1000000)⟩⟩, ⟨.polynomial 17, [63, 14, 6, 72, 32, 67, 51], ⟨269, true, (229677/1000000)⟩⟩]
def state108 : List Endpoint := [⟨269, true, (229677/1000000)⟩, ⟨24, false, (402497/1000000)⟩, ⟨236, true, (89641/500000)⟩, ⟨149, true, (36867/250000)⟩, ⟨146, true, (61701/250000)⟩, ⟨139, true, (31009/200000)⟩, ⟨457, true, (32887/250000)⟩, ⟨569, true, (681/2000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 18, [10, 68, 8, 69, 60, 37, 51], ⟨356, true, (56261/200000)⟩⟩, ⟨.polynomial 82, [55, 38, 60, 15, 4, 68, 50], ⟨147, true, (161209/1000000)⟩⟩, ⟨.polynomial 19, [71, 66, 64, 74, 70, 38, 49], ⟨36, true, (155669/1000000)⟩⟩, ⟨.polynomial 118, [12, 73, 17, 41, 20, 67, 55], ⟨126, true, (231633/1000000)⟩⟩, ⟨.polynomial 24, [77, 64, 72, 39, 74, 67, 57], ⟨246, true, (78687/500000)⟩⟩, ⟨.polynomial 25, [77, 65, 69, 23, 75, 15, 53], ⟨56, true, (173969/1000000)⟩⟩, ⟨.polynomial 26, [43, 66, 0, 69, 74, 16, 59], ⟨456, true, (137333/500000)⟩⟩, ⟨.polynomial 103, [2, 12, 7, 70, 41, 67, 55], ⟨469, true, (288679/1000000)⟩⟩]
def state109 : List Endpoint := [⟨469, true, (288679/1000000)⟩, ⟨456, true, (137333/500000)⟩, ⟨56, true, (173969/1000000)⟩, ⟨246, true, (78687/500000)⟩, ⟨126, true, (231633/1000000)⟩, ⟨36, true, (155669/1000000)⟩, ⟨147, true, (161209/1000000)⟩, ⟨356, true, (56261/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 117, [20, 65, 67, 19, 42, 66, 53], ⟨279, true, (17349/62500)⟩⟩, ⟨.polynomial 104, [78, 67, 72, 76, 27, 15, 60], ⟨357, true, (176107/1000000)⟩⟩, ⟨.polynomial 35, [47, 64, 24, 69, 27, 65, 55], ⟨79, true, (52343/200000)⟩⟩, ⟨.polynomial 37, [43, 65, 21, 70, 74, 66, 56], ⟨379, true, (193637/1000000)⟩⟩, ⟨.polynomial 119, [53, 42, 76], ⟨25, false, (54301/125000)⟩⟩, ⟨.polynomial 120, [10, 38, 73], ⟨13, true, (121821/250000)⟩⟩, ⟨.polynomial 38, [82, 8, 7], ⟨45, true, (108327/200000)⟩⟩, ⟨.polynomial 39, [83, 40, 19], ⟨14, true, (578419/1000000)⟩⟩]
def state110 : List Endpoint := [⟨14, true, (578419/1000000)⟩, ⟨45, true, (108327/200000)⟩, ⟨13, true, (121821/250000)⟩, ⟨25, false, (54301/125000)⟩, ⟨379, true, (193637/1000000)⟩, ⟨79, true, (52343/200000)⟩, ⟨357, true, (176107/1000000)⟩, ⟨279, true, (17349/62500)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨14, true, (578419/1000000)⟩, ⟨45, true, (108327/200000)⟩, ⟨13, true, (121821/250000)⟩, ⟨25, false, (54301/125000)⟩, ⟨379, true, (193637/1000000)⟩, ⟨79, true, (52343/200000)⟩, ⟨357, true, (176107/1000000)⟩, ⟨279, true, (17349/62500)⟩, ⟨469, true, (288679/1000000)⟩, ⟨456, true, (137333/500000)⟩, ⟨246, true, (78687/500000)⟩, ⟨126, true, (231633/1000000)⟩, ⟨147, true, (161209/1000000)⟩, ⟨356, true, (56261/200000)⟩, ⟨269, true, (229677/1000000)⟩, ⟨24, false, (402497/1000000)⟩, ⟨236, true, (89641/500000)⟩, ⟨457, true, (32887/250000)⟩, ⟨15, true, (446673/1000000)⟩, ⟨47, true, (478439/1000000)⟩, ⟨367, true, (2692/15625)⟩, ⟨17, true, (260673/1000000)⟩, ⟨27, true, (1279/10000)⟩, ⟨356, false, (456021/1000000)⟩, ⟨69, true, (248659/1000000)⟩, ⟨689, true, (21143/100000)⟩, ⟨467, true, (45361/200000)⟩, ⟨267, true, (112607/1000000)⟩, ⟨268, true, (83747/500000)⟩, ⟨459, false, (464126171709/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 22, 30, 32, 35, 37, 38, 39, 40, 42, 44, 45, 47, 60, 63, 64, 66, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 41, [46, 24, 8], ⟨49, true, (315169/500000)⟩⟩, ⟨.polynomial 44, [46, 6, 35], ⟨59, true, (89543/200000)⟩⟩, ⟨.polynomial 45, [18, 44, 15], ⟨235, true, (553587/1000000)⟩⟩, ⟨.polynomial 110, [19, 14, 42], ⟨123, true, (100783/200000)⟩⟩, ⟨.polynomial 121, [20, 31, 24], ⟨237, true, (464177/1000000)⟩⟩, ⟨.polynomial 46, [15, 47, 14], ⟨245, true, (6563/12500)⟩⟩, ⟨.polynomial 47, [16, 33, 32], ⟨247, true, (248393/500000)⟩⟩, ⟨.polynomial 51, [35, 21, 32], ⟨289, true, (608601/1000000)⟩⟩]
def state111 : List Endpoint := [⟨289, true, (608601/1000000)⟩, ⟨247, true, (248393/500000)⟩, ⟨245, true, (6563/12500)⟩, ⟨237, true, (464177/1000000)⟩, ⟨123, true, (100783/200000)⟩, ⟨235, true, (553587/1000000)⟩, ⟨59, true, (89543/200000)⟩, ⟨49, true, (315169/500000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 53, [25, 20, 45], ⟨145, true, (385757/1000000)⟩⟩, ⟨.polynomial 122, [26, 47, 43], ⟨459, true, (79387/250000)⟩⟩, ⟨.polynomial 106, [19, 33], ⟨345, true, (38057/250000)⟩⟩, ⟨.polynomial 92, [2], ⟨134, false, (614243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 49, 33, 57, 60, 54, 23], ⟨267, true, (28173/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 50, 34, 58, 60, 2, 54], ⟨347, true, (53309/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [46, 51, 35, 59, 15, 5], ⟨457, true, (32933/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [46, 54, 26, 31, 8, 1, 27], ⟨467, true, (227303/1000000)⟩⟩]
def state112 : List Endpoint := [⟨467, true, (227303/1000000)⟩, ⟨457, true, (32933/250000)⟩, ⟨347, true, (53309/250000)⟩, ⟨267, true, (28173/250000)⟩, ⟨134, false, (614243/1000000)⟩, ⟨345, true, (38057/250000)⟩, ⟨459, true, (79387/250000)⟩, ⟨145, true, (385757/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 55, 27, 32, 23, 20, 49], ⟨679, true, (77421/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 26, 59, 27, 66, 17, 35], ⟨16, true, (239091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [48, 27, 60, 28, 40, 37, 63], ⟨67, true, (158843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [48, 53, 57, 4, 19, 37, 63], ⟨17, true, (130567/500000)⟩⟩]
def state113 : List Endpoint := [⟨17, true, (130567/500000)⟩, ⟨67, true, (158843/1000000)⟩, ⟨16, true, (239091/1000000)⟩, ⟨679, true, (77421/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[1, 3]), (1,[0, 1]), (-1,[0]), ((402497/1000000),[])]
def factor2 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((54301/125000),[])]
def factor3 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-121821/250000),[])]
def factor5 : Polynomial := [((91673/200000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor6 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-315169/500000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[0]), ((-578419/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-89543/200000),[])]
def factor9 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]), (-1,[1]), ((-553587/1000000),[])]
def factor12 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-100783/200000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-608601/1000000),[])]
def factor14 : Polynomial := [((5937/12500),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor15 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((614243/1000000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((170613/250000),[]), (1,[3, 12])]
def factor18 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-239091/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-229677/1000000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-464177/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-130567/500000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-17349/62500),[])]
def factor27 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-28173/250000),[])]
def factor28 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-227303/1000000),[])]
def factor29 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-161209/1000000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-478439/1000000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-176107/1000000),[])]
def factor44 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-158843/1000000),[])]
def factor45 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-77421/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, false, (402497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,4)) ≤ (((402497/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, false, (54301/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((54301/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (121821/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((121821/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (108327/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((108327/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (315169/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((315169/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (578419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((578419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (89543/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((89543/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (553587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((553587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (100783/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((100783/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (608601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((608601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (6563/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((6563/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (614243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((614243/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (79387/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((79387/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (239091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((239091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨269, true, (229677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((229677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (464177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((464177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (130567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((130567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (17349/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((17349/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (28173/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((28173/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (227303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((227303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (161209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((161209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (478439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((478439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (176107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((176107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (158843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((158843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (77421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((77421/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(64399/500000)), ((792237/1000000),(199269/250000)), ((14437/31250),(473823/1000000)), ((681831/1000000),(80037/100000)), ((855343/1000000),(430803/500000)), ((38661/100000),(386867/1000000)), ((326743/1000000),(163707/500000)), ((28173/62500),(45143/100000)), ((168697/200000),(422161/500000)), ((935117/1000000),1), ((69197/500000),(136551/500000)), ((6419/50000),(171761/1000000)), ((11993/12500),1)]

def box0 : Box := [((31103/250000),(158159/500000)), ((30951/250000),(210397/500000)), ((648687/1000000),(108909/125000)), ((424541/1000000),(754247/1000000)), ((530223/1000000),(108909/125000)), ((68369/100000),(218899/250000)), ((262269/1000000),(472451/1000000)), ((36989/125000),(25391/50000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((722743/1000000),1), ((62071/500000),(31657/55000)), ((123761/1000000),(7453/15625)), ((147231/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31103/250000)⟩, ⟨1,0,false,(49923/125000)⟩, ⟨2,1,false,(210397/500000)⟩, ⟨3,1,true,(30951/250000)⟩, ⟨4,0,false,(158159/500000)⟩, ⟨4,2,true,(648687/1000000)⟩, ⟨4,5,true,(68369/100000)⟩, ⟨5,3,false,(754247/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31103/250000),(297177/1000000)), ((30951/250000),(63537/200000)), ((648687/1000000),(108909/125000)), ((424541/1000000),(754247/1000000)), ((635091/1000000),(108909/125000)), ((702831/1000000),(218899/250000)), ((262269/1000000),(472451/1000000)), ((36989/125000),(25391/50000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((722743/1000000),1), ((6221/50000),(31657/55000)), ((30951/250000),(179971/500000)), ((395947/500000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(395947/500000)⟩, ⟨7,0,false,(297177/1000000)⟩, ⟨7,5,true,(702831/1000000)⟩, ⟨8,4,true,(635091/1000000)⟩, ⟨8,12,false,(179971/500000)⟩, ⟨9,12,true,(30951/250000)⟩, ⟨10,11,true,(6221/50000)⟩, ⟨11,1,false,(63537/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31103/250000),(297177/1000000)), ((30951/250000),(147881/500000)), ((349657/500000),(417317/500000)), ((27107/62500),(85851/125000)), ((635091/1000000),(108909/125000)), ((702831/1000000),(218899/250000)), ((262269/1000000),(472451/1000000)), ((36989/125000),(25391/50000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((444597/500000),1), ((6221/50000),(31657/55000)), ((30951/250000),(179971/500000)), ((395947/500000),1)]
def cutGroup2 : List Cut := [⟨11,2,true,(677391/1000000)⟩, ⟨12,1,false,(147881/500000)⟩, ⟨12,2,true,(349657/500000)⟩, ⟨13,10,true,(146481/200000)⟩, ⟨14,3,false,(85851/125000)⟩, ⟨15,2,false,(417317/500000)⟩, ⟨15,3,true,(27107/62500)⟩, ⟨15,10,true,(444597/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31103/250000),(297177/1000000)), ((30951/250000),(147881/500000)), ((349657/500000),(417317/500000)), ((27107/62500),(149173/250000)), ((635091/1000000),(108909/125000)), ((702831/1000000),(43779/50000)), ((79573/250000),(89269/200000)), ((36989/125000),(430247/1000000)), ((224133/1000000),(160739/250000)), ((570207/1000000),(437929/500000)), ((444597/500000),1), ((6221/50000),(94379/250000)), ((30951/250000),(14313/40000)), ((851797/1000000),1)]
def cutGroup3 : List Cut := [⟨15,11,false,(94379/250000)⟩, ⟨16,3,false,(149173/250000)⟩, ⟨17,12,false,(14313/40000)⟩, ⟨18,5,false,(43779/50000)⟩, ⟨18,13,true,(851797/1000000)⟩, ⟨19,6,true,(79573/250000)⟩, ⟨20,6,false,(89269/200000)⟩, ⟨20,7,false,(430247/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31103/250000),(297177/1000000)), ((30951/250000),(270357/1000000)), ((349657/500000),(417317/500000)), ((27107/62500),(149173/250000)), ((635091/1000000),(108909/125000)), ((702831/1000000),(43779/50000)), ((353481/1000000),(89269/200000)), ((36989/125000),(430247/1000000)), ((100347/250000),(160739/250000)), ((653007/1000000),(53791/62500)), ((444597/500000),1), ((6221/50000),(94379/250000)), ((30951/250000),(14313/40000)), ((851797/1000000),1)]
def cutGroup4 : List Cut := [⟨21,1,false,(143397/500000)⟩, ⟨21,6,true,(353481/1000000)⟩, ⟨22,9,true,(653007/1000000)⟩, ⟨23,9,false,(43779/50000)⟩, ⟨24,8,true,(347637/1000000)⟩, ⟨25,9,false,(53791/62500)⟩, ⟨26,8,true,(100347/250000)⟩, ⟨27,1,false,(270357/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31103/250000),(142253/500000)), ((30951/250000),(216609/1000000)), ((349657/500000),(417317/500000)), ((27107/62500),(149173/250000)), ((635091/1000000),(826317/1000000)), ((702831/1000000),(43779/50000)), ((383863/1000000),(89269/200000)), ((326743/1000000),(430247/1000000)), ((100347/250000),(626401/1000000)), ((10797/15625),(53791/62500)), ((444597/500000),1), ((6221/50000),(94379/250000)), ((30951/250000),(14313/40000)), ((851797/1000000),1)]
def cutGroup5 : List Cut := [⟨28,9,true,(328851/500000)⟩, ⟨29,9,true,(10797/15625)⟩, ⟨30,8,false,(626401/1000000)⟩, ⟨31,0,false,(142253/500000)⟩, ⟨31,7,true,(326743/1000000)⟩, ⟨32,1,false,(216609/1000000)⟩, ⟨32,4,false,(826317/1000000)⟩, ⟨32,6,true,(383863/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8177/62500),(142253/500000)), ((30951/250000),(216609/1000000)), ((349657/500000),(80037/100000)), ((110031/250000),(149173/250000)), ((635091/1000000),(80037/100000)), ((702831/1000000),(43779/50000)), ((383863/1000000),(89269/200000)), ((326743/1000000),(430247/1000000)), ((100347/250000),(626401/1000000)), ((727/1000),(53791/62500)), ((444597/500000),1), ((8177/62500),(1437/5000)), ((30951/250000),(14313/40000)), ((851797/1000000),1)]
def cutGroup6 : List Cut := [⟨33,9,true,(359059/500000)⟩, ⟨34,9,true,(727/1000)⟩, ⟨35,0,true,(8177/62500)⟩, ⟨36,11,true,(8177/62500)⟩, ⟨37,2,false,(80037/100000)⟩, ⟨37,3,true,(110031/250000)⟩, ⟨37,11,false,(1437/5000)⟩, ⟨38,4,false,(80037/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(216609/1000000)), ((349657/500000),(80037/100000)), ((110031/250000),(149173/250000)), ((80821/125000),(80037/100000)), ((373477/500000),(431271/500000)), ((383863/1000000),(89269/200000)), ((326743/1000000),(430247/1000000)), ((100347/250000),(626401/1000000)), ((727/1000),(53791/62500)), ((444597/500000),1), ((8177/62500),(1437/5000)), ((127099/1000000),(14313/40000)), ((851797/1000000),1)]
def cutGroup7 : List Cut := [⟨39,5,false,(431271/500000)⟩, ⟨40,12,true,(127099/1000000)⟩, ⟨41,1,true,(127099/1000000)⟩, ⟨0,0,true,(138131/1000000)⟩, ⟨3,1,true,(6419/50000)⟩, ⟨4,0,false,(253719/1000000)⟩, ⟨4,5,true,(373477/500000)⟩, ⟨8,4,true,(80821/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(4323/20000)), ((3563/5000),(199269/250000)), ((14437/31250),(149173/250000)), ((80821/125000),(80037/100000)), ((187471/250000),(431271/500000)), ((383863/1000000),(89269/200000)), ((326743/1000000),(430247/1000000)), ((100347/250000),(626401/1000000)), ((727/1000),(53791/62500)), ((444597/500000),1), ((69197/500000),(1437/5000)), ((6419/50000),(280901/1000000)), ((851797/1000000),1)]
def cutGroup8 : List Cut := [⟨8,12,false,(280901/1000000)⟩, ⟨9,12,true,(6419/50000)⟩, ⟨10,11,true,(69197/500000)⟩, ⟨12,1,false,(4323/20000)⟩, ⟨12,2,true,(3563/5000)⟩, ⟨12,5,true,(187471/250000)⟩, ⟨15,2,false,(199269/250000)⟩, ⟨15,3,true,(14437/31250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(4323/20000)), ((792237/1000000),(199269/250000)), ((14437/31250),(571479/1000000)), ((80821/125000),(80037/100000)), ((187471/250000),(430803/500000)), ((383863/1000000),(89269/200000)), ((326743/1000000),(430247/1000000)), ((100347/250000),(626401/1000000)), ((727/1000),(53791/62500)), ((935117/1000000),1), ((69197/500000),(136551/500000)), ((6419/50000),(265141/1000000)), ((906199/1000000),1)]
def cutGroup9 : List Cut := [⟨15,10,true,(935117/1000000)⟩, ⟨15,11,false,(136551/500000)⟩, ⟨16,3,false,(579711/1000000)⟩, ⟨17,3,false,(571479/1000000)⟩, ⟨17,12,false,(265141/1000000)⟩, ⟨18,5,false,(430803/500000)⟩, ⟨18,13,true,(906199/1000000)⟩, ⟨20,2,true,(792237/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(8569/50000)), ((792237/1000000),(199269/250000)), ((14437/31250),(571479/1000000)), ((80821/125000),(80037/100000)), ((855343/1000000),(430803/500000)), ((383863/1000000),(386867/1000000)), ((326743/1000000),(32999/100000)), ((28173/62500),(626401/1000000)), ((727/1000),(422161/500000)), ((935117/1000000),1), ((69197/500000),(136551/500000)), ((6419/50000),(108277/500000)), ((11993/12500),1)]
def cutGroup10 : List Cut := [⟨20,5,true,(855343/1000000)⟩, ⟨20,6,false,(386867/1000000)⟩, ⟨20,7,false,(32999/100000)⟩, ⟨21,1,false,(8569/50000)⟩, ⟨21,12,false,(108277/500000)⟩, ⟨42,8,true,(28173/62500)⟩, ⟨42,9,false,(422161/500000)⟩, ⟨42,13,true,(11993/12500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((138131/1000000),(253719/1000000)), ((6419/50000),(64399/500000)), ((792237/1000000),(199269/250000)), ((14437/31250),(571479/1000000)), ((64967/100000),(80037/100000)), ((855343/1000000),(430803/500000)), ((38661/100000),(386867/1000000)), ((326743/1000000),(163707/500000)), ((28173/62500),(45143/100000)), ((168697/200000),(422161/500000)), ((935117/1000000),1), ((69197/500000),(136551/500000)), ((6419/50000),(108277/500000)), ((11993/12500),1)]
def cutGroup11 : List Cut := [⟨43,8,false,(623751/1000000)⟩, ⟨44,9,true,(46837/62500)⟩, ⟨27,1,false,(64399/500000)⟩, ⟨27,6,true,(38661/100000)⟩, ⟨27,7,false,(163707/500000)⟩, ⟨27,8,false,(45143/100000)⟩, ⟨27,9,true,(168697/200000)⟩, ⟨45,4,true,(64967/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨46,12,false,(171761/1000000)⟩, ⟨29,3,false,(473823/1000000)⟩, ⟨30,4,true,(681831/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor31.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor31 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hBFP hCQS hEQS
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  exact coordinate_false p hbox hs hstate113


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpppmpp
