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

/-! The scalar contradiction of the BC/FS route Rmmpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpppmpm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨569, false, (65789190621/125000000000)⟩, ⟨469, false, (37231303297/62500000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨359, false, (747511/1000000)⟩, ⟨269, false, (34869/100000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨235, false, (747511/1000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (20558063307/25000000000)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨347, true, (42582777413/250000000000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨345, true, (16091/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (178281258481/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (50307466301/100000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (271878875637/500000000000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,6,9) false (37231303297/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((37231303297/62500000000))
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
    cap_seed hs (2,6,9) true (34869/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((34869/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876239/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876239/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (747511/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((747511/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,4,9) true (104834273211/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((104834273211/125000000000))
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
    cap_seed hs (0,3,9) true (20558063307/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((20558063307/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (81839341323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((81839341323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66635443197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66635443197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,7) true (42582777413/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-42582777413/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (178281258481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-178281258481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (50307466301/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-50307466301/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 4 5 6
def clause : Clause := [[(1,[245, 69]), (-1,[456, 29]), (-1,[256, 49]), (-1,[246, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [[(-1,[34, 256]), (-1,[346, 25]), (-1,[46, 235]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 9 0 4 5 6
def clause : Clause := [[(1,[45, 169]), (-1,[456, 19]), (-1,[56, 149]), (-1,[46, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 5 1 7
def clause : Clause := [[(-1,[15, 679]), (-1,[157, 69]), (1,[17, 569]), (-1,[57, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,6,9⟩
def clause : Clause := [[(-1,[34, 469]), (-1,[46, 349]), (1,[49, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,3,7,9⟩
def clause : Clause := [[(-1,[34, 479]), (-1,[47, 349]), (1,[49, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (1,[269, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [[(-1,[46, 279]), (-1,[469, 27]), (1,[69, 247]), (-1,[49, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [[(-1,[26, 569]), (1,[56, 269]), (-1,[69, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (-1,[16, 267]), (1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (-1,[67, 479]), (1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 7 2 5 6 9
def clause : Clause := [[(-1,[256, 79]), (-1,[569, 27]), (-1,[269, 57]), (1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 46, 40], ⟨356, false, (561511/1000000)⟩⟩, ⟨.polynomial 1, [35, 32, 26], ⟨349, true, (356331/1000000)⟩⟩, ⟨.polynomial 2, [65, 50, 63, 55, 15], ⟨29, true, (1654/15625)⟩⟩, ⟨.polynomial 3, [61, 54, 60, 57, 17], ⟨36, true, (5621/50000)⟩⟩, ⟨.polynomial 4, [48, 43, 46, 44, 10], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [62, 37, 1, 38, 21], ⟨356, true, (168773/1000000)⟩⟩, ⟨.polynomial 6, [69, 32, 60, 48, 18], ⟨246, true, (209/1600)⟩⟩, ⟨.polynomial 7, [64, 30, 57, 40, 18], ⟨357, true, (152961/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (152961/1000000)⟩, ⟨246, true, (209/1600)⟩, ⟨356, true, (168773/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨36, true, (5621/50000)⟩, ⟨29, true, (1654/15625)⟩, ⟨349, true, (356331/1000000)⟩, ⟨356, false, (561511/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 31, 41, 36, 10], ⟨137, true, (163257/1000000)⟩⟩, ⟨.polynomial 9, [2, 29, 49, 35, 13], ⟨456, true, (17893/100000)⟩⟩, ⟨.polynomial 10, [7, 37, 58, 52, 22], ⟨129, true, (28043/250000)⟩⟩, ⟨.polynomial 11, [8, 37, 64, 6, 16], ⟨69, true, (137573/1000000)⟩⟩, ⟨.polynomial 12, [65, 29, 0, 37, 13], ⟨79, true, (4057/31250)⟩⟩, ⟨.polynomial 13, [60, 67, 7, 76, 53, 71, 27], ⟨236, true, (23239/200000)⟩⟩, ⟨.polynomial 14, [55, 68, 38, 77, 54, 69, 28], ⟨126, true, (75447/500000)⟩⟩, ⟨.polynomial 15, [55, 68, 35, 78, 54, 69, 29], ⟨269, true, (1571/8000)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (1571/8000)⟩, ⟨126, true, (75447/500000)⟩, ⟨236, true, (23239/200000)⟩, ⟨79, true, (4057/31250)⟩, ⟨69, true, (137573/1000000)⟩, ⟨129, true, (28043/250000)⟩, ⟨456, true, (17893/100000)⟩, ⟨137, true, (163257/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 69, 36, 79, 55, 70, 20], ⟨45, true, (194297/500000)⟩⟩, ⟨.polynomial 16, [50, 71, 41, 75, 49, 0, 30], ⟨356, true, (221863/1000000)⟩⟩, ⟨.polynomial 16, [51, 72, 42, 76, 50, 1, 17], ⟨14, true, (29691/100000)⟩⟩, ⟨.polynomial 17, [44, 76, 50, 2, 17, 69, 29], ⟨347, true, (91527/500000)⟩⟩, ⟨.polynomial 18, [10, 17, 60, 73, 13, 69, 26], ⟨69, true, (173807/1000000)⟩⟩, ⟨.polynomial 19, [57, 0, 53, 74, 56, 69, 36], ⟨146, true, (191081/1000000)⟩⟩, ⟨.polynomial 20, [80, 62, 57, 84, 76, 69, 28], ⟨36, true, (4751/40000)⟩⟩, ⟨.polynomial 21, [4, 63, 1, 85, 77, 64, 29], ⟨16, true, (34081/250000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (34081/250000)⟩, ⟨36, true, (4751/40000)⟩, ⟨146, true, (191081/1000000)⟩, ⟨69, true, (173807/1000000)⟩, ⟨347, true, (91527/500000)⟩, ⟨14, true, (29691/100000)⟩, ⟨356, true, (221863/1000000)⟩, ⟨45, true, (194297/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [78, 63, 50, 86, 77, 64, 30], ⟨69, true, (20159/100000)⟩⟩, ⟨.polynomial 23, [61, 9, 57, 67, 60, 14, 32], ⟨146, true, (56967/250000)⟩⟩, ⟨.polynomial 24, [88, 58, 66, 82, 86, 59, 34], ⟨56, true, (140143/1000000)⟩⟩, ⟨.polynomial 25, [10, 59, 0, 63, 81, 60, 43], ⟨456, true, (112939/500000)⟩⟩, ⟨.polynomial 26, [21, 19, 66, 64, 71, 60, 36], ⟨467, true, (67629/500000)⟩⟩, ⟨.polynomial 27, [56, 6, 77, 64, 82, 61, 42], ⟨369, true, (30119/200000)⟩⟩, ⟨.polynomial 28, [92, 55, 80, 72, 89, 59, 42], ⟨257, true, (106589/1000000)⟩⟩, ⟨.polynomial 29, [94, 51, 84, 71, 28, 3, 36], ⟨56, true, (19039/125000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (19039/125000)⟩, ⟨257, true, (106589/1000000)⟩, ⟨369, true, (30119/200000)⟩, ⟨467, true, (67629/500000)⟩, ⟨456, true, (112939/500000)⟩, ⟨56, true, (140143/1000000)⟩, ⟨146, true, (56967/250000)⟩, ⟨69, true, (20159/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [4, 80, 0, 59, 86, 54, 46], ⟨169, true, (52283/500000)⟩⟩, ⟨.polynomial 31, [96, 50, 86, 71, 30, 4, 38], ⟨67, true, (1339/12500)⟩⟩, ⟨.polynomial 32, [79, 51, 61, 72, 23, 5, 39], ⟨167, true, (627/6250)⟩⟩, ⟨.polynomial 33, [87, 52, 58, 10, 85, 2, 35], ⟨17, true, (103397/1000000)⟩⟩, ⟨.polynomial 34, [90, 4, 8], ⟨45, true, (47119/100000)⟩⟩, ⟨.polynomial 35, [91, 13, 11], ⟨14, true, (57149/125000)⟩⟩, ⟨.polynomial 36, [92, 4, 9], ⟨47, true, (167689/500000)⟩⟩, ⟨.polynomial 37, [89, 3, 62], ⟨15, true, (289397/1000000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (289397/1000000)⟩, ⟨47, true, (167689/500000)⟩, ⟨14, true, (57149/125000)⟩, ⟨45, true, (47119/100000)⟩, ⟨17, true, (103397/1000000)⟩, ⟨167, true, (627/6250)⟩, ⟨67, true, (1339/12500)⟩, ⟨169, true, (52283/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (289397/1000000)⟩, ⟨47, true, (167689/500000)⟩, ⟨14, true, (57149/125000)⟩, ⟨45, true, (47119/100000)⟩, ⟨167, true, (627/6250)⟩, ⟨56, true, (19039/125000)⟩, ⟨257, true, (106589/1000000)⟩, ⟨369, true, (30119/200000)⟩, ⟨467, true, (67629/500000)⟩, ⟨456, true, (112939/500000)⟩, ⟨146, true, (56967/250000)⟩, ⟨69, true, (20159/100000)⟩, ⟨16, true, (34081/250000)⟩, ⟨36, true, (4751/40000)⟩, ⟨347, true, (91527/500000)⟩, ⟨356, true, (221863/1000000)⟩, ⟨269, true, (1571/8000)⟩, ⟨126, true, (75447/500000)⟩, ⟨236, true, (23239/200000)⟩, ⟨79, true, (4057/31250)⟩, ⟨129, true, (28043/250000)⟩, ⟨357, true, (152961/1000000)⟩, ⟨246, true, (209/1600)⟩, ⟨29, true, (1654/15625)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨359, false, (747511/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨346, true, (83248464751/500000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨345, true, (16091/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (271878875637/500000000000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 27, 29, 32, 33, 37, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 82, 88, 90, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [56, 19, 37], ⟨59, true, (19739/62500)⟩⟩, ⟨.polynomial 39, [19, 54, 16], ⟨235, true, (215529/500000)⟩⟩, ⟨.polynomial 40, [24, 19, 12], ⟨124, true, (509387/1000000)⟩⟩, ⟨.polynomial 41, [25, 55, 11], ⟨247, true, (358883/1000000)⟩⟩, ⟨.polynomial 42, [18, 50, 45], ⟨349, true, (184527/500000)⟩⟩, ⟨.polynomial 43, [45, 43, 9], ⟨156, true, (3579/12500)⟩⟩, ⟨.polynomial 44, [4, 33], ⟨234, true, (28063/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 54, 19, 20, 64, 2, 49], ⟨469, true, (3567/10000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (3567/10000)⟩, ⟨234, true, (28063/200000)⟩, ⟨156, true, (3579/12500)⟩, ⟨349, true, (184527/500000)⟩, ⟨247, true, (358883/1000000)⟩, ⟨124, true, (509387/1000000)⟩, ⟨235, true, (215529/500000)⟩, ⟨59, true, (19739/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [43, 55, 20, 21, 27, 54, 44], ⟨679, true, (9823/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [43, 18, 14, 67, 69, 68], ⟨36, true, (137377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [44, 19, 15, 68, 76, 3, 8], ⟨236, true, (9313/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [45, 20, 16, 69, 43, 55], ⟨469, false, (527971/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 1,9, true⟩, [46, 21, 17, 70, 67, 54, 51], ⟨169, true, (67029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [45, 5, 24, 71, 78, 67], ⟨246, true, (145571/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,1, true⟩, [46, 55, 33, 15, 16, 69], ⟨17, true, (107961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 55, 0, 71, 75, 66, 65], ⟨347, true, (49103/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (49103/250000)⟩, ⟨17, true, (107961/1000000)⟩, ⟨246, true, (145571/1000000)⟩, ⟨169, true, (67029/500000)⟩, ⟨469, false, (527971/1000000)⟩, ⟨236, true, (9313/62500)⟩, ⟨36, true, (137377/1000000)⟩, ⟨679, true, (9823/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [47, 56, 1, 72, 19, 61], ⟨457, true, (106561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [47, 54, 36, 73, 79, 70, 33], ⟨267, true, (26921/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [47, 65, 35, 7, 14, 2, 61], ⟨467, true, (154619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [48, 66, 36, 8, 73, 14, 61], ⟨469, true, (44841/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 29, 73, 6, 83, 22, 20], ⟨16, true, (183521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [48, 30, 74, 7, 82, 22, 77], ⟨67, true, (31417/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [49, 31, 75, 8, 45, 79, 21], ⟨69, true, (9177/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 60, 69, 44, 70, 17, 10], ⟨167, true, (125453/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (125453/1000000)⟩, ⟨69, true, (9177/40000)⟩, ⟨67, true, (31417/250000)⟩, ⟨16, true, (183521/1000000)⟩, ⟨469, true, (44841/125000)⟩, ⟨467, true, (154619/1000000)⟩, ⟨267, true, (26921/250000)⟩, ⟨457, true, (106561/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 64, 67, 7, 89, 88, 87], ⟨27, true, (117997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 65, 68, 8, 74, 40, 72], ⟨367, true, (15853/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 17, 67, 7, 28, 5, 81], ⟨17, true, (176703/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [15, 18, 68, 8, 24, 44, 47], ⟨127, true, (38579/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [16, 19, 69, 9, 82, 44], ⟨279, true, (16371/100000)⟩⟩, ⟨.polynomial 45, [19, 8, 76], ⟨13, true, (206949/500000)⟩⟩, ⟨.polynomial 46, [20, 8, 4], ⟨37, true, (389869/1000000)⟩⟩, ⟨.polynomial 47, [21, 8, 38], ⟨39, true, (517397/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (517397/1000000)⟩, ⟨37, true, (389869/1000000)⟩, ⟨13, true, (206949/500000)⟩, ⟨279, true, (16371/100000)⟩, ⟨127, true, (38579/200000)⟩, ⟨17, true, (176703/1000000)⟩, ⟨367, true, (15853/125000)⟩, ⟨27, true, (117997/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨39, true, (517397/1000000)⟩, ⟨37, true, (389869/1000000)⟩, ⟨13, true, (206949/500000)⟩, ⟨279, true, (16371/100000)⟩, ⟨127, true, (38579/200000)⟩, ⟨17, true, (176703/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨167, true, (125453/1000000)⟩, ⟨69, true, (9177/40000)⟩, ⟨67, true, (31417/250000)⟩, ⟨16, true, (183521/1000000)⟩, ⟨469, true, (44841/125000)⟩, ⟨467, true, (154619/1000000)⟩, ⟨267, true, (26921/250000)⟩, ⟨457, true, (106561/1000000)⟩, ⟨347, true, (49103/250000)⟩, ⟨246, true, (145571/1000000)⟩, ⟨169, true, (67029/500000)⟩, ⟨236, true, (9313/62500)⟩, ⟨679, true, (9823/100000)⟩, ⟨45, true, (47119/100000)⟩, ⟨257, true, (106589/1000000)⟩, ⟨146, true, (56967/250000)⟩, ⟨356, true, (221863/1000000)⟩, ⟨269, true, (1571/8000)⟩, ⟨29, true, (1654/15625)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨359, false, (747511/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 35, 38, 42, 47, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 85, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [55, 10, 22], ⟨14, true, (504389/1000000)⟩⟩, ⟨.polynomial 49, [56, 10, 13], ⟨47, true, (373287/1000000)⟩⟩, ⟨.polynomial 50, [36, 57, 10], ⟨469, false, (413/800)⟩⟩, ⟨.polynomial 51, [56, 8, 45], ⟨15, true, (362703/1000000)⟩⟩, ⟨.polynomial 0, [22, 55, 27], ⟨235, true, (463871/1000000)⟩⟩, ⟨.polynomial 52, [21, 18, 17], ⟨247, true, (203937/500000)⟩⟩, ⟨.polynomial 53, [22, 30, 17], ⟨249, true, (350337/500000)⟩⟩, ⟨.polynomial 54, [28, 11, 49], ⟨125, true, (98121/250000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (98121/250000)⟩, ⟨249, true, (350337/500000)⟩, ⟨247, true, (203937/500000)⟩, ⟨235, true, (463871/1000000)⟩, ⟨15, true, (362703/1000000)⟩, ⟨469, false, (413/800)⟩, ⟨47, true, (373287/1000000)⟩, ⟨14, true, (504389/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [29, 11, 47], ⟨259, true, (363299/1000000)⟩⟩, ⟨.polynomial 1, [24, 56, 52], ⟨349, true, (95603/250000)⟩⟩, ⟨.polynomial 56, [24, 55, 52], ⟨145, true, (292561/1000000)⟩⟩, ⟨.polynomial 57, [53, 51, 18], ⟨156, true, (311453/1000000)⟩⟩, ⟨.polynomial 58, [52, 51, 31], ⟨569, true, (28423/100000)⟩⟩, ⟨.polynomial 6, [73, 24, 68, 6, 47], ⟨246, true, (146701/1000000)⟩⟩, ⟨.polynomial 59, [70, 25, 69, 4, 48], ⟨346, true, (166589/1000000)⟩⟩, ⟨.polynomial 60, [71, 58, 13, 5, 49], ⟨347, true, (202403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (202403/1000000)⟩, ⟨346, true, (166589/1000000)⟩, ⟨246, true, (146701/1000000)⟩, ⟨569, true, (28423/100000)⟩, ⟨156, true, (311453/1000000)⟩, ⟨145, true, (292561/1000000)⟩, ⟨349, true, (95603/250000)⟩, ⟨259, true, (363299/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [36, 58, 69, 5, 49], ⟨457, true, (13561/125000)⟩⟩, ⟨.polynomial 10, [42, 61, 69, 10, 51], ⟨129, true, (7057/62500)⟩⟩, ⟨.polynomial 62, [18, 62, 70, 8, 52], ⟨139, true, (107263/500000)⟩⟩, ⟨.polynomial 12, [73, 38, 27, 62, 16], ⟨79, true, (173381/1000000)⟩⟩, ⟨.polynomial 13, [15, 75, 43, 80, 71, 76, 56], ⟨236, true, (76763/500000)⟩⟩, ⟨.polynomial 14, [13, 76, 9, 81, 72, 20, 57], ⟨126, true, (96851/500000)⟩⟩, ⟨.polynomial 15, [73, 76, 9, 82, 13, 77, 58], ⟨269, true, (653/3125)⟩⟩, ⟨.polynomial 16, [72, 78, 11, 79, 71, 43, 58], ⟨356, true, (244623/1000000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (244623/1000000)⟩, ⟨269, true, (653/3125)⟩, ⟨126, true, (96851/500000)⟩, ⟨236, true, (76763/500000)⟩, ⟨79, true, (173381/1000000)⟩, ⟨139, true, (107263/500000)⟩, ⟨129, true, (7057/62500)⟩, ⟨457, true, (13561/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [72, 78, 41, 80, 5, 79, 59], ⟨369, true, (32847/200000)⟩⟩, ⟨.polynomial 64, [63, 81, 72, 24, 6, 23, 59], ⟨137, true, (183609/1000000)⟩⟩, ⟨.polynomial 20, [82, 77, 11, 85, 81, 21, 55], ⟨36, true, (35929/250000)⟩⟩, ⟨.polynomial 22, [82, 18, 38, 86, 81, 78, 56], ⟨69, true, (233083/1000000)⟩⟩, ⟨.polynomial 23, [78, 5, 76, 21, 13, 10, 58], ⟨146, true, (118173/500000)⟩⟩, ⟨.polynomial 24, [88, 77, 80, 31, 86, 78, 60], ⟨56, true, (159311/1000000)⟩⟩, ⟨.polynomial 25, [50, 78, 0, 80, 85, 79, 67], ⟨456, true, (250599/1000000)⟩⟩, ⟨.polynomial 26, [17, 5, 44, 81, 25, 79, 62], ⟨467, true, (86047/500000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (86047/500000)⟩, ⟨456, true, (250599/1000000)⟩, ⟨56, true, (159311/1000000)⟩, ⟨146, true, (118173/500000)⟩, ⟨69, true, (233083/1000000)⟩, ⟨36, true, (35929/250000)⟩, ⟨137, true, (183609/1000000)⟩, ⟨369, true, (32847/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [31, 79, 76, 33, 84, 16, 66], ⟨137, true, (26009/125000)⟩⟩, ⟨.polynomial 28, [92, 76, 86, 26, 39, 79, 67], ⟨257, true, (110101/1000000)⟩⟩, ⟨.polynomial 66, [7, 4, 10], ⟨35, true, (10953/20000)⟩⟩, ⟨.polynomial 34, [90, 5, 4], ⟨45, true, (50291/100000)⟩⟩, ⟨.polynomial 35, [91, 46, 7], ⟨14, true, (512867/1000000)⟩⟩, ⟨.polynomial 36, [92, 46, 5], ⟨47, true, (195381/500000)⟩⟩, ⟨.polynomial 67, [93, 72, 10], ⟨469, false, (32037/62500)⟩⟩, ⟨.polynomial 38, [92, 19, 78], ⟨59, true, (359381/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (359381/1000000)⟩, ⟨469, false, (32037/62500)⟩, ⟨47, true, (195381/500000)⟩, ⟨14, true, (512867/1000000)⟩, ⟨45, true, (50291/100000)⟩, ⟨35, true, (10953/20000)⟩, ⟨257, true, (110101/1000000)⟩, ⟨137, true, (26009/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (359381/1000000)⟩, ⟨469, false, (32037/62500)⟩, ⟨47, true, (195381/500000)⟩, ⟨14, true, (512867/1000000)⟩, ⟨45, true, (50291/100000)⟩, ⟨35, true, (10953/20000)⟩, ⟨257, true, (110101/1000000)⟩, ⟨137, true, (26009/125000)⟩, ⟨467, true, (86047/500000)⟩, ⟨456, true, (250599/1000000)⟩, ⟨56, true, (159311/1000000)⟩, ⟨146, true, (118173/500000)⟩, ⟨69, true, (233083/1000000)⟩, ⟨36, true, (35929/250000)⟩, ⟨369, true, (32847/200000)⟩, ⟨356, true, (244623/1000000)⟩, ⟨269, true, (653/3125)⟩, ⟨126, true, (96851/500000)⟩, ⟨236, true, (76763/500000)⟩, ⟨79, true, (173381/1000000)⟩, ⟨129, true, (7057/62500)⟩, ⟨457, true, (13561/125000)⟩, ⟨347, true, (202403/1000000)⟩, ⟨246, true, (146701/1000000)⟩, ⟨156, true, (311453/1000000)⟩, ⟨15, true, (362703/1000000)⟩, ⟨17, true, (176703/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨16, true, (183521/1000000)⟩, ⟨469, true, (44841/125000)⟩, ⟨267, true, (26921/250000)⟩, ⟨29, true, (1654/15625)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨359, false, (747511/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 36, 45, 46, 50, 51, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [18, 56, 15], ⟨235, true, (491149/1000000)⟩⟩, ⟨.polynomial 40, [24, 18, 12], ⟨124, true, (576749/1000000)⟩⟩, ⟨.polynomial 41, [25, 32, 10], ⟨247, true, (426479/1000000)⟩⟩, ⟨.polynomial 68, [26, 19, 32], ⟨249, true, (714389/1000000)⟩⟩, ⟨.polynomial 42, [26, 56, 53], ⟨349, true, (388403/1000000)⟩⟩, ⟨.polynomial 69, [26, 56, 53], ⟨145, true, (36811/125000)⟩⟩, ⟨.polynomial 44, [5, 41], ⟨234, true, (1279/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [50, 60, 35, 20, 66, 2, 57], ⟨469, true, (73723/200000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (73723/200000)⟩, ⟨234, true, (1279/8000)⟩, ⟨145, true, (36811/125000)⟩, ⟨349, true, (388403/1000000)⟩, ⟨249, true, (714389/1000000)⟩, ⟨247, true, (426479/1000000)⟩, ⟨124, true, (576749/1000000)⟩, ⟨235, true, (491149/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 61, 36, 21, 27, 60, 52], ⟨679, true, (104417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [51, 18, 19, 69, 75, 2, 8], ⟨236, true, (20263/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 1,9, true⟩, [52, 19, 20, 70, 67, 60, 57], ⟨169, true, (16993/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [51, 3, 23, 71, 76, 7], ⟨246, true, (37531/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [52, 4, 24, 72, 73, 7], ⟨346, true, (42669/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [53, 62, 32, 15, 74, 8], ⟨347, true, (106581/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [53, 62, 40, 72, 19, 68], ⟨357, true, (76757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [54, 63, 41, 73, 19, 9], ⟨457, true, (113267/1000000)⟩⟩]
def state15 : List Endpoint := [⟨457, true, (113267/1000000)⟩, ⟨357, true, (76757/500000)⟩, ⟨347, true, (106581/500000)⟩, ⟨346, true, (42669/250000)⟩, ⟨246, true, (37531/250000)⟩, ⟨169, true, (16993/125000)⟩, ⟨236, true, (20263/125000)⟩, ⟨679, true, (104417/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 61, 35, 74, 78, 72, 32], ⟨267, true, (109471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 70, 34, 7, 14, 3, 68], ⟨467, true, (35189/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 71, 35, 8, 14, 13, 68], ⟨469, true, (373241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [54, 28, 75, 7, 82, 22, 44], ⟨16, true, (20827/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [55, 29, 76, 8, 47, 22, 78], ⟨67, true, (142211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [56, 30, 77, 9, 52, 80, 21], ⟨69, true, (240287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [56, 3, 38, 10, 87, 62], ⟨46, false, (42543/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [57, 4, 39, 11, 57], ⟨246, false, (147019/500000)⟩⟩]
def state16 : List Endpoint := [⟨246, false, (147019/500000)⟩, ⟨46, false, (42543/200000)⟩, ⟨69, true, (240287/1000000)⟩, ⟨67, true, (142211/1000000)⟩, ⟨16, true, (20827/100000)⟩, ⟨469, true, (373241/1000000)⟩, ⟨467, true, (35189/200000)⟩, ⟨267, true, (109471/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [57, 69, 76, 9, 77, 48, 13], ⟨167, true, (128997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 73, 76, 9, 12, 40, 78], ⟨367, true, (131327/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [27, 17, 75, 8, 3, 66], ⟨47, false, (110853/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [28, 18, 76, 9, 30, 7, 84], ⟨17, true, (99721/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [29, 19, 77, 10, 4, 62], ⟨247, false, (592117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [30, 20, 78, 11, 27, 46, 49], ⟨127, true, (44411/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [31, 21, 79, 12, 26, 46], ⟨279, true, (36687/200000)⟩⟩, ⟨.polynomial 45, [44, 11, 84], ⟨13, true, (222493/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (222493/500000)⟩, ⟨279, true, (36687/200000)⟩, ⟨127, true, (44411/200000)⟩, ⟨247, false, (592117/1000000)⟩, ⟨17, true, (99721/500000)⟩, ⟨47, false, (110853/200000)⟩, ⟨367, true, (131327/1000000)⟩, ⟨167, true, (128997/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨13, true, (222493/500000)⟩, ⟨279, true, (36687/200000)⟩, ⟨127, true, (44411/200000)⟩, ⟨247, false, (592117/1000000)⟩, ⟨17, true, (99721/500000)⟩, ⟨47, false, (110853/200000)⟩, ⟨367, true, (131327/1000000)⟩, ⟨167, true, (128997/1000000)⟩, ⟨69, true, (240287/1000000)⟩, ⟨67, true, (142211/1000000)⟩, ⟨16, true, (20827/100000)⟩, ⟨469, true, (373241/1000000)⟩, ⟨467, true, (35189/200000)⟩, ⟨267, true, (109471/1000000)⟩, ⟨457, true, (113267/1000000)⟩, ⟨347, true, (106581/500000)⟩, ⟨246, true, (37531/250000)⟩, ⟨169, true, (16993/125000)⟩, ⟨236, true, (20263/125000)⟩, ⟨679, true, (104417/1000000)⟩, ⟨45, true, (50291/100000)⟩, ⟨257, true, (110101/1000000)⟩, ⟨137, true, (26009/125000)⟩, ⟨146, true, (118173/500000)⟩, ⟨36, true, (35929/250000)⟩, ⟨369, true, (32847/200000)⟩, ⟨356, true, (244623/1000000)⟩, ⟨269, true, (653/3125)⟩, ⟨27, true, (117997/1000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 36, 38, 39, 43, 45, 46, 47, 48, 59, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [24, 9, 6], ⟨37, true, (208627/500000)⟩⟩, ⟨.polynomial 47, [25, 9, 26], ⟨39, true, (274119/500000)⟩⟩, ⟨.polynomial 48, [56, 12, 25], ⟨14, true, (33601/62500)⟩⟩, ⟨.polynomial 49, [57, 12, 15], ⟨47, true, (102789/250000)⟩⟩, ⟨.polynomial 50, [58, 12, 15], ⟨49, true, (22079/31250)⟩⟩, ⟨.polynomial 50, [41, 59, 13], ⟨469, false, (126347/250000)⟩⟩, ⟨.polynomial 70, [42, 2, 50], ⟨79, false, (334519/1000000)⟩⟩, ⟨.polynomial 51, [60, 11, 50], ⟨15, true, (192721/500000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (192721/500000)⟩, ⟨79, false, (334519/1000000)⟩, ⟨469, false, (126347/250000)⟩, ⟨49, true, (22079/31250)⟩, ⟨47, true, (102789/250000)⟩, ⟨14, true, (33601/62500)⟩, ⟨39, true, (274119/500000)⟩, ⟨37, true, (208627/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [26, 59, 34], ⟨235, true, (499727/1000000)⟩⟩, ⟨.polynomial 71, [27, 22, 15], ⟨237, true, (201451/500000)⟩⟩, ⟨.polynomial 52, [26, 23, 22], ⟨247, true, (21777/50000)⟩⟩, ⟨.polynomial 53, [27, 38, 22], ⟨249, true, (29293/40000)⟩⟩, ⟨.polynomial 54, [33, 14, 55], ⟨125, true, (106289/250000)⟩⟩, ⟨.polynomial 55, [34, 14, 54], ⟨259, true, (48317/125000)⟩⟩, ⟨.polynomial 1, [29, 61, 58], ⟨349, true, (199581/500000)⟩⟩, ⟨.polynomial 56, [29, 61, 58], ⟨145, true, (299267/1000000)⟩⟩]
def state19 : List Endpoint := [⟨145, true, (299267/1000000)⟩, ⟨349, true, (199581/500000)⟩, ⟨259, true, (48317/125000)⟩, ⟨125, true, (106289/250000)⟩, ⟨249, true, (29293/40000)⟩, ⟨247, true, (21777/50000)⟩, ⟨237, true, (201451/500000)⟩, ⟨235, true, (499727/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 72, [28, 60, 35], ⟨469, true, (186681/500000)⟩⟩, ⟨.polynomial 57, [60, 59, 24], ⟨156, true, (314997/1000000)⟩⟩, ⟨.polynomial 58, [60, 59, 37], ⟨569, true, (290417/1000000)⟩⟩, ⟨.polynomial 2, [78, 71, 76, 14, 56], ⟨29, true, (53703/500000)⟩⟩, ⟨.polynomial 6, [79, 3, 74, 8, 56], ⟨246, true, (76513/500000)⟩⟩, ⟨.polynomial 59, [76, 4, 75, 6, 57], ⟨346, true, (21689/125000)⟩⟩, ⟨.polynomial 61, [42, 65, 75, 6, 57], ⟨457, true, (56973/500000)⟩⟩, ⟨.polynomial 73, [22, 67, 19, 70, 16], ⟨347, true, (230307/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (230307/1000000)⟩, ⟨457, true, (56973/500000)⟩, ⟨346, true, (21689/125000)⟩, ⟨246, true, (76513/500000)⟩, ⟨29, true, (53703/500000)⟩, ⟨569, true, (290417/1000000)⟩, ⟨156, true, (314997/1000000)⟩, ⟨469, true, (186681/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [4, 69, 76, 12, 60], ⟨129, true, (116937/1000000)⟩⟩, ⟨.polynomial 62, [23, 70, 77, 10, 61], ⟨139, true, (226643/1000000)⟩⟩, ⟨.polynomial 12, [21, 45, 34, 70, 20], ⟨79, true, (19019/100000)⟩⟩, ⟨.polynomial 13, [18, 81, 53, 86, 78, 82, 65], ⟨236, true, (1023/6250)⟩⟩, ⟨.polynomial 14, [15, 82, 10, 87, 79, 25, 66], ⟨126, true, (50853/250000)⟩⟩, ⟨.polynomial 15, [80, 24, 10, 88, 15, 83, 67], ⟨269, true, (215227/1000000)⟩⟩, ⟨.polynomial 16, [79, 84, 12, 85, 78, 50, 67], ⟨356, true, (124959/500000)⟩⟩, ⟨.polynomial 63, [79, 26, 48, 86, 5, 85, 68], ⟨369, true, (84007/500000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (84007/500000)⟩, ⟨356, true, (124959/500000)⟩, ⟨269, true, (215227/1000000)⟩, ⟨126, true, (50853/250000)⟩, ⟨236, true, (1023/6250)⟩, ⟨79, true, (19019/100000)⟩, ⟨139, true, (226643/1000000)⟩, ⟨129, true, (116937/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [86, 18, 15, 90, 27, 83, 63], ⟨69, true, (120799/500000)⟩⟩, ⟨.polynomial 74, [88, 46, 11, 61, 87, 23, 36], ⟨36, true, (30307/200000)⟩⟩, ⟨.polynomial 23, [84, 4, 82, 22, 12, 9, 66], ⟨146, true, (245983/1000000)⟩⟩, ⟨.polynomial 24, [93, 83, 86, 35, 91, 84, 68], ⟨56, true, (10233/62500)⟩⟩, ⟨.polynomial 25, [56, 84, 0, 86, 90, 85, 75], ⟨456, true, (258097/1000000)⟩⟩, ⟨.polynomial 26, [16, 59, 50, 87, 26, 85, 70], ⟨467, true, (18473/100000)⟩⟩, ⟨.polynomial 65, [35, 85, 83, 37, 90, 14, 74], ⟨137, true, (223961/1000000)⟩⟩, ⟨.polynomial 75, [98, 80, 27, 92, 19, 16, 75], ⟨257, true, (14211/125000)⟩⟩]
def state22 : List Endpoint := [⟨257, true, (14211/125000)⟩, ⟨137, true, (223961/1000000)⟩, ⟨467, true, (18473/100000)⟩, ⟨456, true, (258097/1000000)⟩, ⟨56, true, (10233/62500)⟩, ⟨146, true, (245983/1000000)⟩, ⟨36, true, (30307/200000)⟩, ⟨69, true, (120799/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨257, true, (14211/125000)⟩, ⟨137, true, (223961/1000000)⟩, ⟨467, true, (18473/100000)⟩, ⟨456, true, (258097/1000000)⟩, ⟨56, true, (10233/62500)⟩, ⟨146, true, (245983/1000000)⟩, ⟨36, true, (30307/200000)⟩, ⟨69, true, (120799/500000)⟩, ⟨369, true, (84007/500000)⟩, ⟨356, true, (124959/500000)⟩, ⟨269, true, (215227/1000000)⟩, ⟨126, true, (50853/250000)⟩, ⟨236, true, (1023/6250)⟩, ⟨79, true, (19019/100000)⟩, ⟨129, true, (116937/1000000)⟩, ⟨347, true, (230307/1000000)⟩, ⟨457, true, (56973/500000)⟩, ⟨246, true, (76513/500000)⟩, ⟨29, true, (53703/500000)⟩, ⟨469, true, (186681/500000)⟩, ⟨15, true, (192721/500000)⟩, ⟨14, true, (33601/62500)⟩, ⟨247, false, (592117/1000000)⟩, ⟨17, true, (99721/500000)⟩, ⟨47, false, (110853/200000)⟩, ⟨367, true, (131327/1000000)⟩, ⟨67, true, (142211/1000000)⟩, ⟨16, true, (20827/100000)⟩, ⟨267, true, (109471/1000000)⟩, ⟨679, true, (104417/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨145, false, (6954752789/12500000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 32, 37, 43, 44, 45, 46, 49, 50, 53, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [21, 29, 47, 26, 54, 2, 38], ⟨167, true, (16841/125000)⟩⟩, ⟨.polynomial 34, [57, 5, 4], ⟨45, true, (20593/40000)⟩⟩, ⟨.polynomial 35, [58, 29, 7], ⟨14, true, (547253/1000000)⟩⟩, ⟨.polynomial 36, [59, 29, 5], ⟨47, true, (419941/1000000)⟩⟩, ⟨.polynomial 67, [60, 11, 23], ⟨49, true, (17699/25000)⟩⟩, ⟨.polynomial 67, [61, 43, 12], ⟨469, false, (504077/1000000)⟩⟩, ⟨.polynomial 38, [61, 19, 49], ⟨59, true, (37619/100000)⟩⟩, ⟨.polynomial 39, [19, 60, 16], ⟨235, true, (253299/500000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (253299/500000)⟩, ⟨59, true, (37619/100000)⟩, ⟨469, false, (504077/1000000)⟩, ⟨49, true, (17699/25000)⟩, ⟨47, true, (419941/1000000)⟩, ⟨14, true, (547253/1000000)⟩, ⟨45, true, (20593/40000)⟩, ⟨167, true, (16841/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 77, [20, 36, 33], ⟨237, true, (202239/500000)⟩⟩, ⟨.polynomial 40, [26, 20, 14], ⟨124, true, (602421/1000000)⟩⟩, ⟨.polynomial 41, [27, 38, 12], ⟨247, true, (447227/1000000)⟩⟩, ⟨.polynomial 68, [28, 21, 30], ⟨249, true, (148323/200000)⟩⟩, ⟨.polynomial 42, [27, 61, 58], ⟨349, true, (416307/1000000)⟩⟩, ⟨.polynomial 69, [29, 61, 58], ⟨145, true, (149973/500000)⟩⟩, ⟨.polynomial 43, [59, 58, 13], ⟨156, true, (40091/125000)⟩⟩, ⟨.polynomial 78, [6, 37], ⟨234, true, (42591/250000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (42591/250000)⟩, ⟨156, true, (40091/125000)⟩, ⟨145, true, (149973/500000)⟩, ⟨349, true, (416307/1000000)⟩, ⟨249, true, (148323/200000)⟩, ⟨247, true, (447227/1000000)⟩, ⟨124, true, (602421/1000000)⟩, ⟨237, true, (202239/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 66, 43, 22, 11, 3, 63], ⟨469, true, (38361/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 67, 44, 23, 30, 66, 59], ⟨679, true, (21361/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [58, 21, 22, 74, 80, 2, 10], ⟨236, true, (167103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [43, 21, 45, 75, 73, 66, 61], ⟨169, true, (140723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [58, 3, 27, 76, 81, 8], ⟨246, true, (156027/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [59, 4, 28, 77, 78, 8], ⟨346, true, (178961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [60, 68, 35, 18, 79, 9], ⟨347, true, (240647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [60, 68, 46, 78, 21, 9], ⟨457, true, (23147/200000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (23147/200000)⟩, ⟨347, true, (240647/1000000)⟩, ⟨346, true, (178961/1000000)⟩, ⟨246, true, (156027/1000000)⟩, ⟨169, true, (140723/1000000)⟩, ⟨236, true, (167103/1000000)⟩, ⟨679, true, (21361/200000)⟩, ⟨469, true, (38361/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [60, 67, 37, 79, 82, 77, 34], ⟨267, true, (55181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [60, 75, 36, 6, 14, 2, 73], ⟨467, true, (189217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 76, 37, 7, 14, 13, 73], ⟨469, true, (77481/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 30, 80, 6, 86, 24, 47], ⟨16, true, (110177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [61, 31, 81, 7, 58, 24, 83], ⟨67, true, (9151/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [62, 32, 82, 8, 47, 24, 22], ⟨69, true, (249129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [62, 3, 40, 9, 91, 68], ⟨46, false, (23819/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [63, 4, 41, 10, 63], ⟨246, false, (273607/1000000)⟩⟩]
def state26 : List Endpoint := [⟨246, false, (273607/1000000)⟩, ⟨46, false, (23819/125000)⟩, ⟨69, true, (249129/1000000)⟩, ⟨67, true, (9151/62500)⟩, ⟨16, true, (110177/500000)⟩, ⟨469, true, (77481/200000)⟩, ⟨467, true, (189217/1000000)⟩, ⟨267, true, (55181/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [63, 77, 80, 8, 10, 41, 82], ⟨367, true, (133597/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [27, 15, 79, 7, 2, 71], ⟨47, false, (541399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [28, 16, 80, 8, 31, 6, 88], ⟨17, true, (26593/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [29, 17, 81, 9, 3, 67], ⟨247, false, (579397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [30, 18, 82, 10, 26, 47, 50], ⟨127, true, (58939/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [31, 19, 83, 11, 25, 47], ⟨279, true, (196843/1000000)⟩⟩, ⟨.polynomial 45, [44, 10, 88], ⟨13, true, (464889/1000000)⟩⟩, ⟨.polynomial 46, [45, 10, 6], ⟨37, true, (107887/250000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (107887/250000)⟩, ⟨13, true, (464889/1000000)⟩, ⟨279, true, (196843/1000000)⟩, ⟨127, true, (58939/250000)⟩, ⟨247, false, (579397/1000000)⟩, ⟨17, true, (26593/125000)⟩, ⟨47, false, (541399/1000000)⟩, ⟨367, true, (133597/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (107887/250000)⟩, ⟨13, true, (464889/1000000)⟩, ⟨279, true, (196843/1000000)⟩, ⟨127, true, (58939/250000)⟩, ⟨247, false, (579397/1000000)⟩, ⟨17, true, (26593/125000)⟩, ⟨47, false, (541399/1000000)⟩, ⟨367, true, (133597/1000000)⟩, ⟨69, true, (249129/1000000)⟩, ⟨67, true, (9151/62500)⟩, ⟨16, true, (110177/500000)⟩, ⟨469, true, (77481/200000)⟩, ⟨467, true, (189217/1000000)⟩, ⟨267, true, (55181/500000)⟩, ⟨457, true, (23147/200000)⟩, ⟨347, true, (240647/1000000)⟩, ⟨246, true, (156027/1000000)⟩, ⟨169, true, (140723/1000000)⟩, ⟨236, true, (167103/1000000)⟩, ⟨679, true, (21361/200000)⟩, ⟨156, true, (40091/125000)⟩, ⟨45, true, (20593/40000)⟩, ⟨257, true, (14211/125000)⟩, ⟨137, true, (223961/1000000)⟩, ⟨456, true, (258097/1000000)⟩, ⟨146, true, (245983/1000000)⟩, ⟨36, true, (30307/200000)⟩, ⟨369, true, (84007/500000)⟩, ⟨269, true, (215227/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 38, 40, 41, 43, 45, 46, 48, 50, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [26, 8, 27], ⟨39, true, (284339/500000)⟩⟩, ⟨.polynomial 48, [55, 11, 26], ⟨14, true, (559337/1000000)⟩⟩, ⟨.polynomial 49, [56, 11, 14], ⟨47, true, (428633/1000000)⟩⟩, ⟨.polynomial 50, [57, 11, 14], ⟨49, true, (364767/500000)⟩⟩, ⟨.polynomial 50, [40, 58, 12], ⟨469, false, (248273/500000)⟩⟩, ⟨.polynomial 70, [41, 2, 49], ⟨79, false, (158521/500000)⟩⟩, ⟨.polynomial 51, [59, 11, 49], ⟨15, true, (49843/125000)⟩⟩, ⟨.polynomial 71, [25, 20, 14], ⟨237, true, (205531/500000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (205531/500000)⟩, ⟨15, true, (49843/125000)⟩, ⟨79, false, (158521/500000)⟩, ⟨469, false, (248273/500000)⟩, ⟨49, true, (364767/500000)⟩, ⟨47, true, (428633/1000000)⟩, ⟨14, true, (559337/1000000)⟩, ⟨39, true, (284339/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [24, 59, 32], ⟨245, true, (126781/250000)⟩⟩, ⟨.polynomial 52, [25, 22, 21], ⟨247, true, (227803/500000)⟩⟩, ⟨.polynomial 53, [26, 38, 21], ⟨249, true, (758659/1000000)⟩⟩, ⟨.polynomial 54, [33, 14, 54], ⟨125, true, (110611/250000)⟩⟩, ⟨.polynomial 55, [34, 14, 53], ⟨259, true, (403531/1000000)⟩⟩, ⟨.polynomial 1, [28, 60, 57], ⟨349, true, (426647/1000000)⟩⟩, ⟨.polynomial 56, [28, 60, 57], ⟨145, true, (60347/200000)⟩⟩, ⟨.polynomial 72, [27, 59, 34], ⟨469, true, (194511/500000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (194511/500000)⟩, ⟨145, true, (60347/200000)⟩, ⟨349, true, (426647/1000000)⟩, ⟨259, true, (403531/1000000)⟩, ⟨125, true, (110611/250000)⟩, ⟨249, true, (758659/1000000)⟩, ⟨247, true, (227803/500000)⟩, ⟨245, true, (126781/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [58, 57, 35], ⟨569, true, (58561/200000)⟩⟩, ⟨.polynomial 2, [76, 69, 74, 13, 54], ⟨29, true, (110253/1000000)⟩⟩, ⟨.polynomial 6, [77, 2, 72, 7, 54], ⟨246, true, (79479/500000)⟩⟩, ⟨.polynomial 59, [74, 3, 73, 5, 55], ⟨346, true, (181981/1000000)⟩⟩, ⟨.polynomial 61, [41, 63, 73, 5, 55], ⟨457, true, (115989/1000000)⟩⟩, ⟨.polynomial 73, [21, 65, 18, 68, 15], ⟨347, true, (126161/500000)⟩⟩, ⟨.polynomial 10, [4, 67, 74, 11, 58], ⟨129, true, (30201/250000)⟩⟩, ⟨.polynomial 62, [22, 68, 75, 9, 59], ⟨139, true, (236491/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (236491/1000000)⟩, ⟨129, true, (30201/250000)⟩, ⟨347, true, (126161/500000)⟩, ⟨457, true, (115989/1000000)⟩, ⟨346, true, (181981/1000000)⟩, ⟨246, true, (79479/500000)⟩, ⟨29, true, (110253/1000000)⟩, ⟨569, true, (58561/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [20, 43, 32, 68, 19], ⟨79, true, (10179/50000)⟩⟩, ⟨.polynomial 80, [32, 84, 38, 80, 17, 79, 31], ⟨236, true, (169603/1000000)⟩⟩, ⟨.polynomial 14, [14, 80, 46, 85, 77, 24, 64], ⟨126, true, (21001/100000)⟩⟩, ⟨.polynomial 15, [78, 23, 10, 86, 14, 81, 65], ⟨269, true, (27647/125000)⟩⟩, ⟨.polynomial 63, [76, 24, 45, 83, 4, 82, 65], ⟨369, true, (86963/500000)⟩⟩, ⟨.polynomial 81, [48, 84, 76, 83, 0, 26, 65], ⟨367, true, (136177/1000000)⟩⟩, ⟨.polynomial 22, [84, 17, 14, 88, 26, 81, 61], ⟨69, true, (3921/15625)⟩⟩, ⟨.polynomial 74, [86, 44, 11, 60, 85, 23, 35], ⟨36, true, (158343/1000000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (158343/1000000)⟩, ⟨69, true, (3921/15625)⟩, ⟨367, true, (136177/1000000)⟩, ⟨369, true, (86963/500000)⟩, ⟨269, true, (27647/125000)⟩, ⟨126, true, (21001/100000)⟩, ⟨236, true, (169603/1000000)⟩, ⟨79, true, (10179/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨36, true, (158343/1000000)⟩, ⟨69, true, (3921/15625)⟩, ⟨367, true, (136177/1000000)⟩, ⟨369, true, (86963/500000)⟩, ⟨269, true, (27647/125000)⟩, ⟨126, true, (21001/100000)⟩, ⟨236, true, (169603/1000000)⟩, ⟨79, true, (10179/50000)⟩, ⟨129, true, (30201/250000)⟩, ⟨347, true, (126161/500000)⟩, ⟨457, true, (115989/1000000)⟩, ⟨346, true, (181981/1000000)⟩, ⟨246, true, (79479/500000)⟩, ⟨29, true, (110253/1000000)⟩, ⟨469, true, (194511/500000)⟩, ⟨249, true, (758659/1000000)⟩, ⟨247, true, (227803/500000)⟩, ⟨245, true, (126781/250000)⟩, ⟨15, true, (49843/125000)⟩, ⟨14, true, (559337/1000000)⟩, ⟨37, true, (107887/250000)⟩, ⟨13, true, (464889/1000000)⟩, ⟨247, false, (579397/1000000)⟩, ⟨17, true, (26593/125000)⟩, ⟨47, false, (541399/1000000)⟩, ⟨67, true, (9151/62500)⟩, ⟨16, true, (110177/500000)⟩, ⟨267, true, (55181/500000)⟩, ⟨137, true, (223961/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66635443197/125000000000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87111425419/500000000000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 21, 22, 23, 25, 30, 32, 33, 36, 37, 38, 41, 42, 45, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [50, 4, 48, 15, 11, 8, 32], ⟨146, true, (15941/62500)⟩⟩, ⟨.polynomial 24, [59, 49, 52, 22, 57, 50, 34], ⟨56, true, (41639/250000)⟩⟩, ⟨.polynomial 82, [19, 50, 53, 52, 14, 51, 35], ⟨456, true, (66139/250000)⟩⟩, ⟨.polynomial 26, [15, 31, 30, 53, 19, 51, 36], ⟨467, true, (193929/1000000)⟩⟩, ⟨.polynomial 65, [23, 51, 49, 24, 56, 13, 40], ⟨137, true, (116783/500000)⟩⟩, ⟨.polynomial 34, [59, 3, 2], ⟨45, true, (32757/62500)⟩⟩, ⟨.polynomial 35, [60, 32, 5], ⟨14, true, (56841/100000)⟩⟩, ⟨.polynomial 36, [61, 32, 3], ⟨47, true, (86669/200000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (86669/200000)⟩, ⟨14, true, (56841/100000)⟩, ⟨45, true, (32757/62500)⟩, ⟨137, true, (116783/500000)⟩, ⟨467, true, (193929/1000000)⟩, ⟨456, true, (66139/250000)⟩, ⟨56, true, (41639/250000)⟩, ⟨146, true, (15941/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [62, 9, 22], ⟨49, true, (366483/500000)⟩⟩, ⟨.polynomial 38, [62, 16, 50], ⟨59, true, (19479/50000)⟩⟩, ⟨.polynomial 77, [16, 37, 12], ⟨237, true, (208071/500000)⟩⟩, ⟨.polynomial 41, [23, 38, 7], ⟨247, true, (463249/1000000)⟩⟩, ⟨.polynomial 68, [24, 16, 26], ⟨249, true, (192289/250000)⟩⟩, ⟨.polynomial 42, [22, 60, 57], ⟨349, true, (219161/500000)⟩⟩, ⟨.polynomial 69, [24, 60, 57], ⟨145, true, (301989/1000000)⟩⟩, ⟨.polynomial 78, [4, 37], ⟨234, true, (180451/1000000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (180451/1000000)⟩, ⟨145, true, (301989/1000000)⟩, ⟨349, true, (219161/500000)⟩, ⟨249, true, (192289/250000)⟩, ⟨247, true, (463249/1000000)⟩, ⟨237, true, (208071/500000)⟩, ⟨59, true, (19479/50000)⟩, ⟨49, true, (366483/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [55, 64, 42, 16, 8, 25, 62], ⟨467, true, (194967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [56, 65, 43, 17, 8, 3, 62], ⟨469, true, (198553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 66, 44, 18, 25, 65, 58], ⟨679, true, (108707/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [43, 2, 44, 73, 79, 3, 8], ⟨236, true, (86079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [44, 3, 45, 74, 72, 65, 60], ⟨169, true, (143301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [57, 3, 22, 75, 80, 8], ⟨246, true, (161677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [58, 4, 23, 76, 35, 52], ⟨269, false, (311977/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [59, 67, 30, 15, 78, 9], ⟨347, true, (64669/250000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (64669/250000)⟩, ⟨269, false, (311977/1000000)⟩, ⟨246, true, (161677/1000000)⟩, ⟨169, true, (143301/1000000)⟩, ⟨236, true, (86079/500000)⟩, ⟨679, true, (108707/1000000)⟩, ⟨469, true, (198553/500000)⟩, ⟨467, true, (194967/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [59, 67, 47, 77, 18, 9], ⟨457, true, (3667/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [59, 66, 32, 78, 81, 76, 29], ⟨267, true, (111207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [59, 74, 31, 6, 14, 2, 72], ⟨467, true, (198767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 75, 32, 7, 14, 13, 72], ⟨469, true, (199883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 25, 79, 6, 85, 21, 46], ⟨16, true, (228717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [60, 26, 80, 7, 58, 21, 82], ⟨67, true, (18557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 27, 81, 8, 43, 21, 20], ⟨69, true, (129817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [61, 3, 35, 9, 90, 67], ⟨46, false, (170751/1000000)⟩⟩]
def state35 : List Endpoint := [⟨46, false, (170751/1000000)⟩, ⟨69, true, (129817/500000)⟩, ⟨67, true, (18557/125000)⟩, ⟨16, true, (228717/1000000)⟩, ⟨469, true, (199883/500000)⟩, ⟨467, true, (198767/1000000)⟩, ⟨267, true, (111207/1000000)⟩, ⟨457, true, (3667/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨46, false, (170751/1000000)⟩, ⟨69, true, (129817/500000)⟩, ⟨67, true, (18557/125000)⟩, ⟨16, true, (228717/1000000)⟩, ⟨469, true, (199883/500000)⟩, ⟨467, true, (198767/1000000)⟩, ⟨267, true, (111207/1000000)⟩, ⟨457, true, (3667/31250)⟩, ⟨347, true, (64669/250000)⟩, ⟨269, false, (311977/1000000)⟩, ⟨246, true, (161677/1000000)⟩, ⟨169, true, (143301/1000000)⟩, ⟨236, true, (86079/500000)⟩, ⟨679, true, (108707/1000000)⟩, ⟨14, true, (56841/100000)⟩, ⟨45, true, (32757/62500)⟩, ⟨137, true, (116783/500000)⟩, ⟨146, true, (15941/62500)⟩, ⟨36, true, (158343/1000000)⟩, ⟨367, true, (136177/1000000)⟩, ⟨369, true, (86963/500000)⟩, ⟨269, true, (27647/125000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (747511/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨15, false, (81839341323/125000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (5545247211/12500000000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 27, 31, 32, 34, 35, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [23, 4, 21, 10, 23], ⟨246, false, (255297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 5, 22, 11, 24], ⟨469, false, (246693/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [0, 15, 39, 7, 2, 31], ⟨47, false, (65999/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 16, 40, 8, 17, 6, 47], ⟨17, true, (6979/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [2, 17, 41, 9, 3, 27], ⟨247, false, (70767/125000)⟩⟩, ⟨.polynomial 46, [23, 7, 24], ⟨37, true, (13843/31250)⟩⟩, ⟨.polynomial 47, [24, 7, 26], ⟨39, true, (591903/1000000)⟩⟩, ⟨.polynomial 48, [53, 10, 24], ⟨14, true, (576773/1000000)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (576773/1000000)⟩, ⟨39, true, (591903/1000000)⟩, ⟨37, true, (13843/31250)⟩, ⟨247, false, (70767/125000)⟩, ⟨17, true, (6979/31250)⟩, ⟨47, false, (65999/125000)⟩, ⟨469, false, (246693/500000)⟩, ⟨246, false, (255297/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [54, 10, 13], ⟨47, true, (440223/1000000)⟩⟩, ⟨.polynomial 50, [55, 10, 13], ⟨49, true, (1881/2500)⟩⟩, ⟨.polynomial 50, [39, 56, 14], ⟨69, false, (345909/1000000)⟩⟩, ⟨.polynomial 50, [40, 57, 12], ⟨469, false, (486041/1000000)⟩⟩, ⟨.polynomial 70, [41, 3, 49], ⟨79, false, (76363/250000)⟩⟩, ⟨.polynomial 51, [58, 9, 49], ⟨15, true, (25583/62500)⟩⟩, ⟨.polynomial 71, [26, 20, 33], ⟨237, true, (209771/500000)⟩⟩, ⟨.polynomial 52, [25, 21, 20], ⟨247, true, (471651/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (471651/1000000)⟩, ⟨237, true, (209771/500000)⟩, ⟨15, true, (25583/62500)⟩, ⟨79, false, (76363/250000)⟩, ⟨469, false, (486041/1000000)⟩, ⟨69, false, (345909/1000000)⟩, ⟨49, true, (1881/2500)⟩, ⟨47, true, (440223/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [26, 37, 20], ⟨249, true, (782619/1000000)⟩⟩, ⟨.polynomial 1, [25, 57, 54], ⟨349, true, (111169/250000)⟩⟩, ⟨.polynomial 56, [25, 57, 54], ⟨145, true, (18959/62500)⟩⟩, ⟨.polynomial 72, [24, 56, 32], ⟨469, true, (200237/500000)⟩⟩, ⟨.polynomial 58, [55, 54, 33], ⟨569, true, (294707/1000000)⟩⟩, ⟨.polynomial 2, [71, 65, 70, 11, 51], ⟨29, true, (113083/1000000)⟩⟩, ⟨.polynomial 59, [69, 2, 68, 4, 51], ⟨346, true, (37589/200000)⟩⟩, ⟨.polynomial 61, [38, 59, 68, 4, 51], ⟨457, true, (117537/1000000)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (117537/1000000)⟩, ⟨346, true, (37589/200000)⟩, ⟨29, true, (113083/1000000)⟩, ⟨569, true, (294707/1000000)⟩, ⟨469, true, (200237/500000)⟩, ⟨145, true, (18959/62500)⟩, ⟨349, true, (111169/250000)⟩, ⟨249, true, (782619/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 83, [72, 4, 70, 45, 13], ⟨246, true, (83567/500000)⟩⟩, ⟨.polynomial 9, [0, 4, 68, 5, 34], ⟨456, true, (138631/500000)⟩⟩, ⟨.polynomial 73, [20, 63, 17, 66, 13], ⟨347, true, (33613/125000)⟩⟩, ⟨.polynomial 10, [5, 65, 71, 10, 56], ⟨129, true, (124403/1000000)⟩⟩, ⟨.polynomial 62, [21, 66, 72, 10, 57], ⟨139, true, (30777/125000)⟩⟩, ⟨.polynomial 12, [19, 42, 30, 66, 17], ⟨79, true, (217959/1000000)⟩⟩, ⟨.polynomial 84, [13, 43, 51, 67, 18], ⟨279, true, (217359/1000000)⟩⟩, ⟨.polynomial 80, [50, 81, 37, 78, 16, 77, 28], ⟨236, true, (11041/62500)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (11041/62500)⟩, ⟨279, true, (217359/1000000)⟩, ⟨79, true, (217959/1000000)⟩, ⟨139, true, (30777/125000)⟩, ⟨129, true, (124403/1000000)⟩, ⟨347, true, (33613/125000)⟩, ⟨456, true, (138631/500000)⟩, ⟨246, true, (83567/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 85, [38, 22, 45, 82, 1, 78, 29], ⟨269, true, (57493/250000)⟩⟩, ⟨.polynomial 63, [74, 23, 44, 80, 4, 79, 63], ⟨369, true, (44739/250000)⟩⟩, ⟨.polynomial 81, [47, 81, 74, 80, 0, 25, 63], ⟨367, true, (141879/1000000)⟩⟩, ⟨.polynomial 86, [16, 83, 21, 10, 27, 78, 66], ⟨126, true, (217773/1000000)⟩⟩, ⟨.polynomial 74, [83, 42, 13, 58, 82, 21, 31], ⟨36, true, (165121/1000000)⟩⟩, ⟨.polynomial 87, [83, 6, 17, 59, 27, 43, 32], ⟨69, true, (266969/1000000)⟩⟩, ⟨.polynomial 23, [80, 5, 79, 21, 15, 10, 63], ⟨146, true, (132563/500000)⟩⟩, ⟨.polynomial 26, [14, 55, 45, 81, 23, 80, 65], ⟨467, true, (12627/62500)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (12627/62500)⟩, ⟨146, true, (132563/500000)⟩, ⟨69, true, (266969/1000000)⟩, ⟨36, true, (165121/1000000)⟩, ⟨126, true, (217773/1000000)⟩, ⟨367, true, (141879/1000000)⟩, ⟨369, true, (44739/250000)⟩, ⟨269, true, (57493/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨467, true, (12627/62500)⟩, ⟨146, true, (132563/500000)⟩, ⟨69, true, (266969/1000000)⟩, ⟨36, true, (165121/1000000)⟩, ⟨126, true, (217773/1000000)⟩, ⟨367, true, (141879/1000000)⟩, ⟨369, true, (44739/250000)⟩, ⟨269, true, (57493/250000)⟩, ⟨236, true, (11041/62500)⟩, ⟨279, true, (217359/1000000)⟩, ⟨79, true, (217959/1000000)⟩, ⟨347, true, (33613/125000)⟩, ⟨456, true, (138631/500000)⟩, ⟨246, true, (83567/500000)⟩, ⟨457, true, (117537/1000000)⟩, ⟨29, true, (113083/1000000)⟩, ⟨469, true, (200237/500000)⟩, ⟨249, true, (782619/1000000)⟩, ⟨15, true, (25583/62500)⟩, ⟨14, true, (576773/1000000)⟩, ⟨67, true, (18557/125000)⟩, ⟨16, true, (228717/1000000)⟩, ⟨267, true, (111207/1000000)⟩, ⟨679, true, (108707/1000000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨59, false, (654708256861/1000000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (81839341323/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 23, 26, 32, 42, 43, 46, 53, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 75, [48, 34, 17, 43, 15, 14, 29], ⟨257, true, (120521/1000000)⟩⟩, ⟨.polynomial 76, [20, 24, 38, 21, 43, 1, 30], ⟨167, true, (146549/1000000)⟩⟩, ⟨.polynomial 35, [46, 23, 3], ⟨14, true, (586843/1000000)⟩⟩, ⟨.polynomial 36, [47, 23, 3], ⟨47, true, (13859/31250)⟩⟩, ⟨.polynomial 67, [48, 6, 20], ⟨49, true, (760443/1000000)⟩⟩, ⟨.polynomial 67, [49, 34, 7], ⟨469, false, (239353/500000)⟩⟩, ⟨.polynomial 88, [35, 16, 42], ⟨47, false, (131929/250000)⟩⟩, ⟨.polynomial 38, [50, 17, 41], ⟨59, true, (403959/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (403959/1000000)⟩, ⟨47, false, (131929/250000)⟩, ⟨469, false, (239353/500000)⟩, ⟨49, true, (760443/1000000)⟩, ⟨47, true, (13859/31250)⟩, ⟨14, true, (586843/1000000)⟩, ⟨167, true, (146549/1000000)⟩, ⟨257, true, (120521/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 77, [16, 30, 13], ⟨237, true, (214871/500000)⟩⟩, ⟨.polynomial 41, [22, 31, 9], ⟨247, true, (480373/1000000)⟩⟩, ⟨.polynomial 68, [23, 17, 26], ⟨249, true, (39879/50000)⟩⟩, ⟨.polynomial 89, [36, 20, 47], ⟨247, false, (14147/25000)⟩⟩, ⟨.polynomial 42, [23, 51, 48], ⟨349, true, (56863/125000)⟩⟩, ⟨.polynomial 78, [4, 1], ⟨234, true, (192027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [46, 54, 35, 17, 10, 25, 52], ⟨467, true, (40847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 55, 36, 18, 10, 2, 52], ⟨469, true, (408837/1000000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (408837/1000000)⟩, ⟨467, true, (40847/200000)⟩, ⟨234, true, (192027/1000000)⟩, ⟨349, true, (56863/125000)⟩, ⟨247, false, (14147/25000)⟩, ⟨249, true, (39879/50000)⟩, ⟨247, true, (480373/1000000)⟩, ⟨237, true, (214871/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 56, 37, 19, 26, 55, 49], ⟨679, true, (443/4000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [10, 2, 37, 61, 66, 3, 8], ⟨236, true, (90101/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [11, 3, 38, 62, 60, 55, 51], ⟨169, true, (5813/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [48, 3, 21, 63, 50, 11], ⟨56, false, (232331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [49, 4, 22, 64, 49], ⟨69, false, (168419/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [50, 5, 23, 65, 36, 46], ⟨269, false, (296799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [51, 58, 32, 18, 67, 9], ⟨347, true, (136373/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [51, 57, 33, 66, 69, 64, 30], ⟨267, true, (14057/125000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (14057/125000)⟩, ⟨347, true, (136373/500000)⟩, ⟨269, false, (296799/1000000)⟩, ⟨69, false, (168419/500000)⟩, ⟨56, false, (232331/1000000)⟩, ⟨169, true, (5813/40000)⟩, ⟨236, true, (90101/500000)⟩, ⟨679, true, (443/4000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [51, 64, 28, 6, 14, 1, 62], ⟨467, true, (207847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 65, 29, 7, 14, 12, 62], ⟨469, true, (411211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 38, 67, 39, 73, 23, 44], ⟨16, true, (236183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [53, 39, 68, 40, 51, 23, 70], ⟨67, true, (37571/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [16, 3, 4, 41, 43, 23, 38], ⟨69, true, (136353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [54, 3, 36, 42, 77, 58], ⟨46, false, (149271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [55, 4, 37, 43, 55], ⟨246, false, (14691/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [25, 14, 67, 6, 1, 60], ⟨47, false, (63839/125000)⟩⟩]
def state44 : List Endpoint := [⟨47, false, (63839/125000)⟩, ⟨246, false, (14691/62500)⟩, ⟨46, false, (149271/1000000)⟩, ⟨69, true, (136353/500000)⟩, ⟨67, true, (37571/250000)⟩, ⟨16, true, (236183/1000000)⟩, ⟨469, true, (411211/1000000)⟩, ⟨467, true, (207847/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨47, false, (63839/125000)⟩, ⟨246, false, (14691/62500)⟩, ⟨69, true, (136353/500000)⟩, ⟨67, true, (37571/250000)⟩, ⟨16, true, (236183/1000000)⟩, ⟨469, true, (411211/1000000)⟩, ⟨467, true, (207847/1000000)⟩, ⟨267, true, (14057/125000)⟩, ⟨347, true, (136373/500000)⟩, ⟨269, false, (296799/1000000)⟩, ⟨69, false, (168419/500000)⟩, ⟨56, false, (232331/1000000)⟩, ⟨169, true, (5813/40000)⟩, ⟨236, true, (90101/500000)⟩, ⟨679, true, (443/4000)⟩, ⟨249, true, (39879/50000)⟩, ⟨469, false, (239353/500000)⟩, ⟨167, true, (146549/1000000)⟩, ⟨257, true, (120521/1000000)⟩, ⟨36, true, (165121/1000000)⟩, ⟨367, true, (141879/1000000)⟩, ⟨369, true, (44739/250000)⟩, ⟨269, true, (57493/250000)⟩, ⟨246, true, (83567/500000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 26, 30, 31, 35, 37, 38, 39, 45, 56, 57, 59, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [16, 14, 31, 6, 39, 10], ⟨67, false, (34391/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [17, 15, 32, 7, 2, 26], ⟨247, false, (274477/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [18, 16, 33, 8, 17, 24], ⟨279, true, (229199/1000000)⟩⟩, ⟨.polynomial 47, [22, 5, 24], ⟨39, true, (616783/1000000)⟩⟩, ⟨.polynomial 49, [43, 7, 10], ⟨47, true, (451131/1000000)⟩⟩, ⟨.polynomial 49, [5, 44, 8], ⟨467, false, (66857/250000)⟩⟩, ⟨.polynomial 50, [45, 8, 11], ⟨49, true, (776917/1000000)⟩⟩, ⟨.polynomial 50, [34, 46, 12], ⟨69, false, (5226/15625)⟩⟩]
def state45 : List Endpoint := [⟨69, false, (5226/15625)⟩, ⟨49, true, (776917/1000000)⟩, ⟨467, false, (66857/250000)⟩, ⟨47, true, (451131/1000000)⟩, ⟨39, true, (616783/1000000)⟩, ⟨279, true, (229199/1000000)⟩, ⟨247, false, (274477/500000)⟩, ⟨67, false, (34391/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [35, 47, 10], ⟨469, false, (472969/1000000)⟩⟩, ⟨.polynomial 71, [22, 16, 29], ⟨237, true, (434537/1000000)⟩⟩, ⟨.polynomial 52, [33, 17, 16], ⟨247, true, (487437/1000000)⟩⟩, ⟨.polynomial 90, [0, 8, 42], ⟨249, true, (202409/250000)⟩⟩, ⟨.polynomial 90, [37, 1, 43], ⟨279, false, (147901/500000)⟩⟩, ⟨.polynomial 55, [31, 10, 42], ⟨259, true, (2767/6250)⟩⟩, ⟨.polynomial 1, [22, 48, 45], ⟨349, true, (229373/500000)⟩⟩, ⟨.polynomial 72, [21, 46, 29], ⟨469, true, (411597/1000000)⟩⟩]
def state46 : List Endpoint := [⟨469, true, (411597/1000000)⟩, ⟨349, true, (229373/500000)⟩, ⟨259, true, (2767/6250)⟩, ⟨279, false, (147901/500000)⟩, ⟨249, true, (202409/250000)⟩, ⟨247, true, (487437/1000000)⟩, ⟨237, true, (434537/1000000)⟩, ⟨469, false, (472969/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [46, 45, 30], ⟨569, true, (1187/4000)⟩⟩, ⟨.polynomial 2, [60, 54, 59, 10, 45], ⟨29, true, (58059/500000)⟩⟩, ⟨.polynomial 91, [41, 15, 6, 25, 16], ⟨269, true, (235639/1000000)⟩⟩, ⟨.polynomial 83, [60, 3, 58, 0, 11], ⟨246, true, (2812/15625)⟩⟩, ⟨.polynomial 92, [61, 3, 22, 56, 29], ⟨56, true, (35687/200000)⟩⟩, ⟨.polynomial 92, [32, 30, 23, 57, 62], ⟨569, false, (468753/1000000)⟩⟩, ⟨.polynomial 93, [63, 39, 26, 29, 21], ⟨126, true, (233719/1000000)⟩⟩, ⟨.polynomial 9, [3, 6, 59, 7, 32], ⟨456, true, (308909/1000000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (308909/1000000)⟩, ⟨126, true, (233719/1000000)⟩, ⟨569, false, (468753/1000000)⟩, ⟨56, true, (35687/200000)⟩, ⟨246, true, (2812/15625)⟩, ⟨269, true, (235639/1000000)⟩, ⟨29, true, (58059/500000)⟩, ⟨569, true, (1187/4000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 94, [4, 38, 31, 8, 33], ⟨467, true, (223107/1000000)⟩⟩, ⟨.polynomial 95, [20, 39, 28, 56, 19], ⟨79, true, (239089/1000000)⟩⟩, ⟨.polynomial 96, [16, 57, 15, 60, 13], ⟨347, true, (72467/250000)⟩⟩, ⟨.polynomial 97, [16, 41, 34, 58, 21], ⟨279, true, (240969/1000000)⟩⟩, ⟨.polynomial 62, [24, 60, 65, 13, 55], ⟨139, true, (256053/1000000)⟩⟩, ⟨.polynomial 98, [61, 43, 60, 41, 20], ⟨179, true, (18781/200000)⟩⟩, ⟨.polynomial 80, [50, 73, 37, 70, 20, 69, 30], ⟨236, true, (1503/8000)⟩⟩, ⟨.polynomial 15, [67, 24, 14, 74, 17, 70, 40], ⟨45, true, (67933/125000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (67933/125000)⟩, ⟨236, true, (1503/8000)⟩, ⟨179, true, (18781/200000)⟩, ⟨139, true, (256053/1000000)⟩, ⟨279, true, (240969/1000000)⟩, ⟨347, true, (72467/250000)⟩, ⟨79, true, (239089/1000000)⟩, ⟨467, true, (223107/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨45, true, (67933/125000)⟩, ⟨236, true, (1503/8000)⟩, ⟨179, true, (18781/200000)⟩, ⟨139, true, (256053/1000000)⟩, ⟨279, true, (240969/1000000)⟩, ⟨347, true, (72467/250000)⟩, ⟨79, true, (239089/1000000)⟩, ⟨467, true, (223107/1000000)⟩, ⟨456, true, (308909/1000000)⟩, ⟨126, true, (233719/1000000)⟩, ⟨569, false, (468753/1000000)⟩, ⟨56, true, (35687/200000)⟩, ⟨246, true, (2812/15625)⟩, ⟨29, true, (58059/500000)⟩, ⟨569, true, (1187/4000)⟩, ⟨469, true, (411597/1000000)⟩, ⟨49, true, (776917/1000000)⟩, ⟨467, false, (66857/250000)⟩, ⟨47, true, (451131/1000000)⟩, ⟨247, false, (274477/500000)⟩, ⟨67, false, (34391/200000)⟩, ⟨47, false, (63839/125000)⟩, ⟨67, true, (37571/250000)⟩, ⟨267, true, (14057/125000)⟩, ⟨169, true, (5813/40000)⟩, ⟨679, true, (443/4000)⟩, ⟨27, true, (117997/1000000)⟩, ⟨249, false, (876239/1000000)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨49, false, (104834273211/125000000000)⟩, ⟨14, false, (751447/1000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (36291370133/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (20165726789/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 25, 26, 27, 30, 31, 32, 35, 39, 44, 46, 56, 57, 58, 59, 60, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 85, [23, 16, 25, 40, 4, 37, 21], ⟨269, true, (249937/1000000)⟩⟩, ⟨.polynomial 63, [35, 17, 25, 39, 4, 38, 31], ⟨369, true, (183989/1000000)⟩⟩, ⟨.polynomial 81, [27, 40, 35, 39, 0, 20, 31], ⟨367, true, (147621/1000000)⟩⟩, ⟨.polynomial 99, [28, 3, 34, 14, 18, 39, 20], ⟨59, true, (107563/250000)⟩⟩, ⟨.polynomial 100, [39, 10, 18, 30, 3, 40, 24], ⟨259, true, (117029/250000)⟩⟩, ⟨.polynomial 87, [42, 9, 20, 31, 21, 28, 24], ⟨69, true, (5769/20000)⟩⟩, ⟨.polynomial 36, [43, 28, 13], ⟨47, true, (466391/1000000)⟩⟩, ⟨.polynomial 67, [44, 36, 22], ⟨69, false, (167039/500000)⟩⟩]
def state49 : List Endpoint := [⟨69, false, (167039/500000)⟩, ⟨47, true, (466391/1000000)⟩, ⟨69, true, (5769/20000)⟩, ⟨259, true, (117029/250000)⟩, ⟨59, true, (107563/250000)⟩, ⟨367, true, (147621/1000000)⟩, ⟨369, true, (183989/1000000)⟩, ⟨269, true, (249937/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [37, 14, 39], ⟨47, false, (253293/500000)⟩⟩, ⟨.polynomial 77, [10, 32, 6], ⟨237, true, (27997/62500)⟩⟩, ⟨.polynomial 101, [22, 45, 18], ⟨245, true, (581877/1000000)⟩⟩, ⟨.polynomial 102, [0, 38, 6], ⟨459, true, (86877/500000)⟩⟩, ⟨.polynomial 41, [24, 35, 19], ⟨247, true, (515531/1000000)⟩⟩, ⟨.polynomial 89, [40, 17, 44], ⟨247, false, (54227/100000)⟩⟩, ⟨.polynomial 89, [1, 18, 45], ⟨249, true, (1699/2000)⟩⟩, ⟨.polynomial 42, [20, 48, 46], ⟨349, true, (118967/250000)⟩⟩]
def state50 : List Endpoint := [⟨349, true, (118967/250000)⟩, ⟨249, true, (1699/2000)⟩, ⟨247, false, (54227/100000)⟩, ⟨247, true, (515531/1000000)⟩, ⟨459, true, (86877/500000)⟩, ⟨245, true, (581877/1000000)⟩, ⟨237, true, (27997/62500)⟩, ⟨47, false, (253293/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 103, [48, 47, 18], ⟨149, true, (55981/200000)⟩⟩, ⟨.polynomial 104, [24, 48, 42], ⟨469, true, (426857/1000000)⟩⟩, ⟨.polynomial 105, [10, 28], ⟨59, false, (38539/62500)⟩⟩, ⟨.polynomial 78, [9, 5], ⟨234, true, (105251/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [11, 27, 42, 57, 61, 0, 10], ⟨236, true, (9651/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [50, 3, 15, 58, 34, 48], ⟨269, false, (136999/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [51, 53, 28, 15, 60, 6], ⟨347, true, (296827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 5,9, false⟩, [52, 54, 29, 16, 19, 11], ⟨579, true, (24311/250000)⟩⟩]
def state51 : List Endpoint := [⟨579, true, (24311/250000)⟩, ⟨347, true, (296827/1000000)⟩, ⟨269, false, (136999/500000)⟩, ⟨236, true, (9651/50000)⟩, ⟨234, true, (105251/500000)⟩, ⟨59, false, (38539/62500)⟩, ⟨469, true, (426857/1000000)⟩, ⟨149, true, (55981/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨579, true, (24311/250000)⟩, ⟨347, true, (296827/1000000)⟩, ⟨269, false, (136999/500000)⟩, ⟨236, true, (9651/50000)⟩, ⟨59, false, (38539/62500)⟩, ⟨149, true, (55981/200000)⟩, ⟨349, true, (118967/250000)⟩, ⟨249, true, (1699/2000)⟩, ⟨247, false, (54227/100000)⟩, ⟨247, true, (515531/1000000)⟩, ⟨269, true, (249937/1000000)⟩, ⟨179, true, (18781/200000)⟩, ⟨279, true, (240969/1000000)⟩, ⟨79, true, (239089/1000000)⟩, ⟨126, true, (233719/1000000)⟩, ⟨246, true, (2812/15625)⟩, ⟨123, false, (163629410389/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 23, 26, 28, 30, 33, 36, 52, 56, 57, 58, 59, 60, 63] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [4, 0, 13, 21, 22, 20, 10], ⟨267, true, (116669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [17, 20, 15, 4, 10, 2, 18], ⟨467, true, (11291/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [18, 21, 16, 5, 9, 8, 7], ⟨469, true, (215407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [19, 22, 17, 6, 15, 21, 14], ⟨679, true, (114291/1000000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (114291/1000000)⟩, ⟨469, true, (215407/500000)⟩, ⟨467, true, (11291/50000)⟩, ⟨267, true, (116669/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨247, false, (54227/100000)⟩, ⟨467, true, (11291/50000)⟩, ⟨267, true, (116669/1000000)⟩, ⟨246, true, (2812/15625)⟩, ⟨269, false, (136999/500000)⟩, ⟨469, true, (215407/500000)⟩, ⟨679, true, (114291/1000000)⟩]
def zeroTest : BaryTest := ⟨(2,4,7),6,6,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-88210263/13556750000) := by decide +kernel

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate52 (⟨247, false, (54227/100000)⟩) (by decide +kernel), hstate52 (⟨467, true, (11291/50000)⟩) (by decide +kernel), hstate52 (⟨267, true, (116669/1000000)⟩) (by decide +kernel), hstate52 (⟨246, true, (2812/15625)⟩) (by decide +kernel), hstate52 (⟨269, false, (136999/500000)⟩) (by decide +kernel), hstate52 (⟨469, true, (215407/500000)⟩) (by decide +kernel), hstate52 (⟨679, true, (114291/1000000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmpppmpm
