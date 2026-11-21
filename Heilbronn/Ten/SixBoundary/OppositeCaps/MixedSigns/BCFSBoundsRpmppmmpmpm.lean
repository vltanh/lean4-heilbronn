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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmpmp

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpmpm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-196862590679/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8200344017927/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-659692791/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20052996608707/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-145736591/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1256584249389/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11879733716611/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-15020228923/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7351310047261/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-102070197663/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-22051419267/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2498346764135247/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (25598486911/31500500000)⟩, ⟨469, false, (10448795747/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (4424989/7843750)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6727227137/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10556145555801/50200000000000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (51087636970433/125500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11225656667/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (25598486911/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25598486911/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (10448795747/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((10448795747/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (4424989/7843750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((4424989/7843750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2067008697/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2067008697/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52705717503/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52705717503/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51775343333/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51775343333/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2067008697/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2067008697/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (170370609039391/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((170370609039391/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51637806377/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51637806377/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6123408035821/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6123408035821/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6727227137/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6727227137/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (28503373/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-28503373/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (10556145555801/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-10556145555801/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (59058409/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-59058409/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (51087636970433/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-51087636970433/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (143430101611/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-143430101611/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11225656667/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmpmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11225656667/63001000000))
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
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
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by simpa [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 57, 41], ⟨245, true, (292779/1000000)⟩⟩, ⟨.polynomial 1, [63, 58, 62, 59, 15], ⟨126, true, (150861/1000000)⟩⟩, ⟨.polynomial 2, [63, 57, 61, 59, 16], ⟨269, true, (133313/1000000)⟩⟩, ⟨.polynomial 3, [84, 49, 82, 51, 27], ⟨356, true, (40213/250000)⟩⟩, ⟨.polynomial 4, [52, 48, 51, 50, 7], ⟨138, true, (108933/1000000)⟩⟩, ⟨.polynomial 5, [65, 39, 64, 41, 18], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [90, 40, 76, 68, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 7, [87, 39, 77, 55, 28], ⟨139, true, (119323/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (119323/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (108933/1000000)⟩, ⟨356, true, (40213/250000)⟩, ⟨269, true, (133313/1000000)⟩, ⟨126, true, (150861/1000000)⟩, ⟨245, true, (292779/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 37, 60, 44, 16], ⟨478, true, (109483/1000000)⟩⟩, ⟨.polynomial 9, [68, 41, 2, 47, 18], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 10, [38, 91, 53, 84, 2, 83, 30], ⟨137, true, (136971/1000000)⟩⟩, ⟨.polynomial 11, [10, 78, 49, 93, 70, 84, 20], ⟨47, true, (133361/1000000)⟩⟩, ⟨.polynomial 12, [63, 81, 49, 89, 58, 87, 31], ⟨346, true, (63519/500000)⟩⟩, ⟨.polynomial 13, [93, 70, 59, 98, 92, 71, 30], ⟨16, true, (53371/500000)⟩⟩, ⟨.polynomial 14, [60, 70, 58, 72, 9, 71, 31], ⟨168, true, (98189/1000000)⟩⟩, ⟨.polynomial 15, [100, 61, 72, 95, 98, 63, 31], ⟨56, true, (144431/1000000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (144431/1000000)⟩, ⟨168, true, (98189/1000000)⟩, ⟨16, true, (53371/500000)⟩, ⟨346, true, (63519/500000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨137, true, (136971/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (109483/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 11, 85, 67, 91, 62, 40], ⟨468, true, (60487/500000)⟩⟩, ⟨.polynomial 17, [1, 12, 86, 65, 89, 63, 41], ⟨568, true, (143161/1000000)⟩⟩, ⟨.polynomial 18, [17, 64, 75, 69, 79, 66, 34], ⟨456, true, (7503/40000)⟩⟩, ⟨.polynomial 19, [80, 8, 73, 70, 79, 65, 35], ⟨467, true, (4997/40000)⟩⟩, ⟨.polynomial 20, [101, 56, 93, 71, 98, 62, 42], ⟨357, true, (174741/1000000)⟩⟩, ⟨.polynomial 21, [94, 56, 89, 63, 93, 57, 43], ⟨578, true, (114679/1000000)⟩⟩, ⟨.polynomial 22, [87, 12, 65, 84, 85, 58, 28], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 23, [109, 56, 85, 96, 107, 63, 45], ⟨257, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨578, true, (114679/1000000)⟩, ⟨357, true, (174741/1000000)⟩, ⟨467, true, (4997/40000)⟩, ⟨456, true, (7503/40000)⟩, ⟨568, true, (143161/1000000)⟩, ⟨468, true, (60487/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 51, 14, 78, 17, 4, 36], ⟨167, true, (48929/500000)⟩⟩, ⟨.polynomial 25, [87, 52, 61, 22, 85, 55, 26], ⟨127, true, (155089/1000000)⟩⟩, ⟨.polynomial 26, [107, 54, 100, 69, 106, 57, 30], ⟨79, true, (1501/12500)⟩⟩, ⟨.polynomial 27, [106, 13, 73], ⟨13, true, (146371/500000)⟩⟩, ⟨.polynomial 28, [16, 99, 64], ⟨14, true, (319361/1000000)⟩⟩, ⟨.polynomial 29, [105, 98, 12], ⟨48, true, (153487/500000)⟩⟩, ⟨.polynomial 30, [103, 3, 61], ⟨59, true, (1913/6250)⟩⟩, ⟨.polynomial 31, [97, 29, 77], ⟨123, true, (336861/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (336861/1000000)⟩, ⟨59, true, (1913/6250)⟩, ⟨48, true, (153487/500000)⟩, ⟨14, true, (319361/1000000)⟩, ⟨13, true, (146371/500000)⟩, ⟨79, true, (1501/12500)⟩, ⟨127, true, (155089/1000000)⟩, ⟨167, true, (48929/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [93, 89, 13], ⟨245, true, (14943/40000)⟩⟩, ⟨.polynomial 33, [90, 86, 15], ⟨258, true, (329161/1000000)⟩⟩, ⟨.polynomial 34, [10, 11, 65], ⟨259, true, (89751/250000)⟩⟩, ⟨.polynomial 35, [14, 78, 66], ⟨359, true, (360741/1000000)⟩⟩, ⟨.polynomial 36, [72, 16, 11], ⟨146, true, (315783/1000000)⟩⟩, ⟨.polynomial 37, [73, 28, 66], ⟨148, true, (295483/1000000)⟩⟩, ⟨.polynomial 38, [18, 32, 65], ⟨469, true, (80291/250000)⟩⟩, ⟨.polynomial 39, [72, 17, 68], ⟨158, true, (300679/1000000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (300679/1000000)⟩, ⟨469, true, (80291/250000)⟩, ⟨148, true, (295483/1000000)⟩, ⟨146, true, (315783/1000000)⟩, ⟨359, true, (360741/1000000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (329161/1000000)⟩, ⟨245, true, (14943/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨158, true, (300679/1000000)⟩, ⟨469, true, (80291/250000)⟩, ⟨148, true, (295483/1000000)⟩, ⟨146, true, (315783/1000000)⟩, ⟨359, true, (360741/1000000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (329161/1000000)⟩, ⟨245, true, (14943/40000)⟩, ⟨123, true, (336861/1000000)⟩, ⟨59, true, (1913/6250)⟩, ⟨48, true, (153487/500000)⟩, ⟨14, true, (319361/1000000)⟩, ⟨13, true, (146371/500000)⟩, ⟨79, true, (1501/12500)⟩, ⟨127, true, (155089/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨578, true, (114679/1000000)⟩, ⟨357, true, (174741/1000000)⟩, ⟨456, true, (7503/40000)⟩, ⟨56, true, (144431/1000000)⟩, ⟨168, true, (98189/1000000)⟩, ⟨16, true, (53371/500000)⟩, ⟨346, true, (63519/500000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨137, true, (136971/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (119323/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (108933/1000000)⟩, ⟨356, true, (40213/250000)⟩, ⟨126, true, (150861/1000000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10556145555801/50200000000000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 40, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 72, 73, 76, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 97, 99, 101, 102, 104, 109, 110, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 55], ⟨248, true, (123959/1000000)⟩⟩, ⟨.polynomial 41, [13, 53], ⟨17, true, (107629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 25, 86, 89, 84, 20, 65], ⟨567, true, (51137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 70, 25, 90, 13, 73, 5], ⟨468, true, (151683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [55, 64, 2, 28, 89, 74, 33], ⟨378, true, (95821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 65, 3, 29, 14, 66, 63], ⟨579, true, (119317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 65, 4, 88, 96, 81, 37], ⟨267, true, (101153/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 66, 5, 89, 17, 69, 9], ⟨478, true, (151683/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (151683/1000000)⟩, ⟨267, true, (101153/1000000)⟩, ⟨579, true, (119317/1000000)⟩, ⟨378, true, (95821/1000000)⟩, ⟨468, true, (151683/1000000)⟩, ⟨567, true, (51137/500000)⟩, ⟨17, true, (107629/1000000)⟩, ⟨248, true, (123959/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 2, 21, 90, 100, 15, 84], ⟨247, true, (70937/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [58, 3, 22, 91, 93, 28, 10], ⟨467, true, (71179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 31, 90, 32, 103, 18, 89], ⟨236, true, (61559/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 41, 86, 0, 100, 97, 93], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [57, 79, 43, 1, 18, 80, 12], ⟨568, true, (165019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 80, 44, 2, 86, 8, 70], ⟨678, true, (59927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 81, 45, 3, 30, 79, 70], ⟨679, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [59, 81, 8, 4, 43, 42, 71], ⟨169, true, (3927/40000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (3927/40000)⟩, ⟨679, true, (3953/40000)⟩, ⟨678, true, (59927/500000)⟩, ⟨568, true, (165019/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (61559/500000)⟩, ⟨467, true, (71179/500000)⟩, ⟨247, true, (70937/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 35, 91, 93, 107, 27, 99], ⟨16, true, (74749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 36, 92, 94, 93, 22], ⟨269, true, (5771/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [61, 37, 93, 95, 60, 82], ⟨146, false, (61939/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [62, 38, 94, 96, 60, 80], ⟨469, false, (62357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 23, 51, 97, 99, 90, 49], ⟨368, true, (9469/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [63, 81, 35, 12, 68, 66], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 82, 36, 13, 101, 92, 51], ⟨378, true, (99447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [65, 83, 37, 14, 99, 49], ⟨479, true, (113179/1000000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (113179/1000000)⟩, ⟨378, true, (99447/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (9469/100000)⟩, ⟨469, false, (62357/100000)⟩, ⟨146, false, (61939/100000)⟩, ⟨269, true, (5771/40000)⟩, ⟨16, true, (74749/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 84, 49, 95, 28, 85, 82], ⟨579, true, (1897/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 1, 90, 96, 92, 28, 9], ⟨167, true, (59793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 1, 91, 44, 38, 109, 107], ⟨17, true, (148177/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 1, 17, 87, 119, 118, 117], ⟨27, true, (128911/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [8, 13, 4, 18, 106, 59, 56], ⟨127, true, (201521/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 14, 5, 19, 105, 11], ⟨279, true, (136173/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 87, 47, 89, 60, 97, 9], ⟨367, true, (50479/500000)⟩⟩, ⟨.polynomial 42, [24, 5], ⟨124, true, (727589/1000000)⟩⟩]
def state8 : List Endpoint := [⟨124, true, (727589/1000000)⟩, ⟨367, true, (50479/500000)⟩, ⟨279, true, (136173/1000000)⟩, ⟨127, true, (201521/1000000)⟩, ⟨27, true, (128911/1000000)⟩, ⟨17, true, (148177/1000000)⟩, ⟨167, true, (59793/500000)⟩, ⟨579, true, (1897/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨124, true, (727589/1000000)⟩, ⟨367, true, (50479/500000)⟩, ⟨279, true, (136173/1000000)⟩, ⟨127, true, (201521/1000000)⟩, ⟨27, true, (128911/1000000)⟩, ⟨17, true, (148177/1000000)⟩, ⟨167, true, (59793/500000)⟩, ⟨579, true, (1897/15625)⟩, ⟨479, true, (113179/1000000)⟩, ⟨378, true, (99447/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (9469/100000)⟩, ⟨469, false, (62357/100000)⟩, ⟨146, false, (61939/100000)⟩, ⟨16, true, (74749/500000)⟩, ⟨679, true, (3953/40000)⟩, ⟨678, true, (59927/500000)⟩, ⟨568, true, (165019/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (61559/500000)⟩, ⟨247, true, (70937/200000)⟩, ⟨478, true, (151683/1000000)⟩, ⟨267, true, (101153/1000000)⟩, ⟨468, true, (151683/1000000)⟩, ⟨567, true, (51137/500000)⟩, ⟨248, true, (123959/1000000)⟩, ⟨245, true, (14943/40000)⟩, ⟨79, true, (1501/12500)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (144431/1000000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨356, true, (40213/250000)⟩, ⟨126, true, (150861/1000000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 31, 39, 45, 47, 52, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 106, 107, 109, 111, 112, 113, 114, 116, 117, 119, 120, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [22, 15], ⟨249, true, (176707/250000)⟩⟩, ⟨.polynomial 44, [82, 15, 68], ⟨13, true, (167749/500000)⟩⟩, ⟨.polynomial 45, [83, 20, 3], ⟨37, true, (30993/100000)⟩⟩, ⟨.polynomial 46, [82, 79, 26], ⟨48, true, (337683/1000000)⟩⟩, ⟨.polynomial 47, [34, 31, 12], ⟨49, true, (18331/50000)⟩⟩, ⟨.polynomial 48, [83, 10, 65], ⟨15, true, (334177/1000000)⟩⟩, ⟨.polynomial 49, [35, 82, 23], ⟨58, true, (8049/20000)⟩⟩, ⟨.polynomial 50, [25, 83, 23], ⟨78, true, (164413/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (164413/500000)⟩, ⟨58, true, (8049/20000)⟩, ⟨15, true, (334177/1000000)⟩, ⟨49, true, (18331/50000)⟩, ⟨48, true, (337683/1000000)⟩, ⟨37, true, (30993/100000)⟩, ⟨13, true, (167749/500000)⟩, ⟨249, true, (176707/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [27, 81, 41], ⟨235, true, (37697/100000)⟩⟩, ⟨.polynomial 52, [28, 43, 76], ⟨123, true, (366979/1000000)⟩⟩, ⟨.polynomial 53, [29, 32, 11], ⟨237, true, (325229/1000000)⟩⟩, ⟨.polynomial 54, [56, 14, 72], ⟨247, false, (290987/500000)⟩⟩, ⟨.polynomial 55, [40, 15, 72], ⟨125, true, (21309/50000)⟩⟩, ⟨.polynomial 56, [86, 85, 30], ⟨258, true, (351019/1000000)⟩⟩, ⟨.polynomial 57, [42, 16, 21], ⟨259, true, (9731/25000)⟩⟩, ⟨.polynomial 58, [76, 36, 73], ⟨148, true, (337683/1000000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (337683/1000000)⟩, ⟨259, true, (9731/25000)⟩, ⟨258, true, (351019/1000000)⟩, ⟨125, true, (21309/50000)⟩, ⟨247, false, (290987/500000)⟩, ⟨237, true, (325229/1000000)⟩, ⟨123, true, (366979/1000000)⟩, ⟨235, true, (37697/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [40, 23, 31], ⟨569, true, (322507/1000000)⟩⟩, ⟨.polynomial 60, [102, 49, 101, 16, 62], ⟨29, true, (105937/1000000)⟩⟩, ⟨.polynomial 61, [8, 43, 93, 18, 58], ⟨234, true, (135259/1000000)⟩⟩, ⟨.polynomial 2, [93, 4, 18, 92, 65], ⟨269, true, (6007/40000)⟩⟩, ⟨.polynomial 62, [20, 42, 94, 23, 8], ⟨126, true, (31733/200000)⟩⟩, ⟨.polynomial 63, [11, 91, 96, 92, 70], ⟨138, true, (59011/500000)⟩⟩, ⟨.polynomial 64, [3, 6, 22, 92, 61], ⟨248, true, (129311/1000000)⟩⟩, ⟨.polynomial 6, [107, 54, 100, 23, 76], ⟨129, true, (25483/250000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (25483/250000)⟩, ⟨248, true, (129311/1000000)⟩, ⟨138, true, (59011/500000)⟩, ⟨126, true, (31733/200000)⟩, ⟨269, true, (6007/40000)⟩, ⟨234, true, (135259/1000000)⟩, ⟨29, true, (105937/1000000)⟩, ⟨569, true, (322507/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [22, 83, 101, 93, 76], ⟨139, true, (31821/250000)⟩⟩, ⟨.polynomial 9, [24, 84, 1, 87, 66], ⟨149, true, (6243/62500)⟩⟩, ⟨.polynomial 10, [83, 108, 92, 20, 1, 104, 77], ⟨137, true, (36467/250000)⟩⟩, ⟨.polynomial 65, [53, 32, 92, 31, 27, 105, 70], ⟨47, true, (84697/500000)⟩⟩, ⟨.polynomial 14, [95, 14, 39, 15, 6, 101, 76], ⟨168, true, (111523/1000000)⟩⟩, ⟨.polynomial 18, [55, 96, 102, 100, 103, 98, 76], ⟨456, true, (2487/12500)⟩⟩, ⟨.polynomial 19, [104, 3, 52, 101, 50, 97, 77], ⟨467, true, (142657/1000000)⟩⟩, ⟨.polynomial 66, [31, 42, 15, 50, 8, 98, 71], ⟨346, true, (146423/1000000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (146423/1000000)⟩, ⟨467, true, (142657/1000000)⟩, ⟨456, true, (2487/12500)⟩, ⟨168, true, (111523/1000000)⟩, ⟨47, true, (84697/500000)⟩, ⟨137, true, (36467/250000)⟩, ⟨149, true, (6243/62500)⟩, ⟨139, true, (31821/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [114, 93, 110, 103, 29, 97, 85], ⟨357, true, (35963/200000)⟩⟩, ⟨.polynomial 21, [111, 17, 25, 98, 26, 94, 86], ⟨578, true, (72673/500000)⟩⟩, ⟨.polynomial 67, [56, 8, 49, 34, 14, 95, 47], ⟨279, true, (154949/1000000)⟩⟩, ⟨.polynomial 68, [120, 18, 30, 108, 17, 5, 79], ⟨56, true, (33121/200000)⟩⟩, ⟨.polynomial 23, [121, 96, 36, 114, 120, 100, 89], ⟨257, true, (135807/1000000)⟩⟩, ⟨.polynomial 69, [63, 94, 99, 40, 22, 98, 81], ⟨157, true, (1279/12500)⟩⟩, ⟨.polynomial 26, [120, 95, 32, 104, 36, 45, 75], ⟨79, true, (142803/1000000)⟩⟩, ⟨.polynomial 28, [11, 44, 100], ⟨14, true, (410571/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (410571/1000000)⟩, ⟨79, true, (142803/1000000)⟩, ⟨157, true, (1279/12500)⟩, ⟨257, true, (135807/1000000)⟩, ⟨56, true, (33121/200000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨578, true, (72673/500000)⟩, ⟨357, true, (35963/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (410571/1000000)⟩, ⟨79, true, (142803/1000000)⟩, ⟨157, true, (1279/12500)⟩, ⟨257, true, (135807/1000000)⟩, ⟨56, true, (33121/200000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨578, true, (72673/500000)⟩, ⟨357, true, (35963/200000)⟩, ⟨346, true, (146423/1000000)⟩, ⟨467, true, (142657/1000000)⟩, ⟨456, true, (2487/12500)⟩, ⟨168, true, (111523/1000000)⟩, ⟨47, true, (84697/500000)⟩, ⟨149, true, (6243/62500)⟩, ⟨139, true, (31821/250000)⟩, ⟨129, true, (25483/250000)⟩, ⟨138, true, (59011/500000)⟩, ⟨126, true, (31733/200000)⟩, ⟨569, true, (322507/1000000)⟩, ⟨148, true, (337683/1000000)⟩, ⟨258, true, (351019/1000000)⟩, ⟨247, false, (290987/500000)⟩, ⟨237, true, (325229/1000000)⟩, ⟨235, true, (37697/100000)⟩, ⟨78, true, (164413/500000)⟩, ⟨48, true, (337683/1000000)⟩, ⟨37, true, (30993/100000)⟩, ⟨249, true, (176707/250000)⟩, ⟨124, true, (727589/1000000)⟩, ⟨367, true, (50479/500000)⟩, ⟨127, true, (201521/1000000)⟩, ⟨27, true, (128911/1000000)⟩, ⟨17, true, (148177/1000000)⟩, ⟨167, true, (59793/500000)⟩, ⟨579, true, (1897/15625)⟩, ⟨378, true, (99447/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨146, false, (61939/100000)⟩, ⟨16, true, (74749/500000)⟩, ⟨236, true, (61559/500000)⟩, ⟨356, true, (40213/250000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 23, 24, 26, 28, 29, 31, 32, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 59, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [82, 32, 2], ⟨15, true, (343497/1000000)⟩⟩, ⟨.polynomial 31, [41, 18, 72], ⟨123, true, (374783/1000000)⟩⟩, ⟨.polynomial 32, [80, 79, 12], ⟨245, true, (1203/3125)⟩⟩, ⟨.polynomial 71, [6, 33, 5], ⟨125, true, (13739/31250)⟩⟩, ⟨.polynomial 34, [7, 9, 38], ⟨259, true, (103041/250000)⟩⟩, ⟨.polynomial 36, [70, 14, 38], ⟨146, true, (355243/1000000)⟩⟩, ⟨.polynomial 39, [8, 12, 69], ⟨158, true, (170333/500000)⟩⟩, ⟨.polynomial 40, [32, 68], ⟨248, true, (3409/25000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (3409/25000)⟩, ⟨158, true, (170333/500000)⟩, ⟨146, true, (355243/1000000)⟩, ⟨259, true, (103041/250000)⟩, ⟨125, true, (13739/31250)⟩, ⟨245, true, (1203/3125)⟩, ⟨123, true, (374783/1000000)⟩, ⟨15, true, (343497/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [30, 29], ⟨234, true, (140209/1000000)⟩⟩, ⟨.polynomial 73, [8], ⟨13, true, (343497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 18, 93, 95, 92, 17, 78], ⟨567, true, (2057/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 82, 50, 96, 36, 85, 30], ⟨468, true, (161957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 83, 51, 97, 36, 47, 75], ⟨678, true, (12769/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 15, 45, 95, 102, 10, 41], ⟨247, true, (183/500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 16, 46, 96, 101, 91, 31], ⟨267, true, (25563/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 17, 47, 97, 98, 25, 9], ⟨467, true, (76871/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (76871/500000)⟩, ⟨267, true, (25563/250000)⟩, ⟨247, true, (183/500)⟩, ⟨678, true, (12769/100000)⟩, ⟨468, true, (161957/1000000)⟩, ⟨567, true, (2057/20000)⟩, ⟨13, true, (343497/1000000)⟩, ⟨234, true, (140209/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [73, 18, 48, 98, 41, 83, 35], ⟨478, true, (41353/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 28, 97, 56, 107, 15, 96], ⟨236, true, (63901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 59, 95, 0, 49, 44, 100], ⟨67, true, (127463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [72, 90, 36, 1, 42, 92], ⟨356, true, (40767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 91, 37, 2, 40, 92, 13], ⟨568, true, (44329/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 92, 38, 3, 26, 91, 83], ⟨679, true, (101729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [58, 51, 7, 4, 37, 36, 84], ⟨169, true, (10047/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 33, 100, 101, 111, 23, 22], ⟨16, true, (10677/62500)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (10677/62500)⟩, ⟨169, true, (10047/100000)⟩, ⟨679, true, (101729/1000000)⟩, ⟨568, true, (44329/250000)⟩, ⟨356, true, (40767/250000)⟩, ⟨67, true, (127463/1000000)⟩, ⟨236, true, (63901/500000)⟩, ⟨478, true, (41353/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [76, 34, 101, 102, 52, 20], ⟨126, true, (79963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 19, 0, 103, 104, 99, 41], ⟨368, true, (47827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [77, 91, 56, 12, 17, 101], ⟨347, true, (10569/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 92, 57, 13, 106, 101, 43], ⟨378, true, (12931/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [79, 93, 58, 14, 55, 41], ⟨479, true, (29177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 94, 59, 15, 24, 95, 93], ⟨579, true, (7929/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [51, 14, 15, 108, 58, 60], ⟨126, true, (160039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 2, 101, 4, 102, 25, 8], ⟨167, true, (62329/500000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (62329/500000)⟩, ⟨126, true, (160039/1000000)⟩, ⟨579, true, (7929/62500)⟩, ⟨479, true, (29177/250000)⟩, ⟨378, true, (12931/125000)⟩, ⟨347, true, (10569/50000)⟩, ⟨368, true, (47827/500000)⟩, ⟨126, true, (79963/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (62329/500000)⟩, ⟨126, true, (160039/1000000)⟩, ⟨579, true, (7929/62500)⟩, ⟨479, true, (29177/250000)⟩, ⟨378, true, (12931/125000)⟩, ⟨368, true, (47827/500000)⟩, ⟨16, true, (10677/62500)⟩, ⟨679, true, (101729/1000000)⟩, ⟨568, true, (44329/250000)⟩, ⟨356, true, (40767/250000)⟩, ⟨67, true, (127463/1000000)⟩, ⟨236, true, (63901/500000)⟩, ⟨478, true, (41353/250000)⟩, ⟨467, true, (76871/500000)⟩, ⟨267, true, (25563/250000)⟩, ⟨678, true, (12769/100000)⟩, ⟨468, true, (161957/1000000)⟩, ⟨567, true, (2057/20000)⟩, ⟨13, true, (343497/1000000)⟩, ⟨248, true, (3409/25000)⟩, ⟨245, true, (1203/3125)⟩, ⟨15, true, (343497/1000000)⟩, ⟨79, true, (142803/1000000)⟩, ⟨157, true, (1279/12500)⟩, ⟨257, true, (135807/1000000)⟩, ⟨56, true, (33121/200000)⟩, ⟨279, true, (154949/1000000)⟩, ⟨578, true, (72673/500000)⟩, ⟨357, true, (35963/200000)⟩, ⟨47, true, (84697/500000)⟩, ⟨149, true, (6243/62500)⟩, ⟨129, true, (25483/250000)⟩, ⟨569, true, (322507/1000000)⟩, ⟨124, true, (727589/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨146, false, (61939/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 29, 31, 33, 34, 35, 36, 37, 38, 39, 44, 45, 47, 50, 60, 68, 69, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 2, 65, 28, 18, 21, 76], ⟨17, true, (83071/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [37, 1, 14, 61, 85, 84, 83], ⟨27, true, (65217/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 2, 15, 62, 63, 61, 34], ⟨579, true, (127459/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [38, 10, 6, 16, 36, 4, 34], ⟨127, true, (53719/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 62, 31, 27, 13, 70, 9], ⟨367, true, (12669/125000)⟩⟩, ⟨.polynomial 42, [19, 5], ⟨124, true, (2293/3125)⟩⟩, ⟨.polynomial 43, [20, 13], ⟨249, true, (710831/1000000)⟩⟩, ⟨.polynomial 44, [87, 13, 73], ⟨13, true, (11151/31250)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (11151/31250)⟩, ⟨249, true, (710831/1000000)⟩, ⟨124, true, (2293/3125)⟩, ⟨367, true, (12669/125000)⟩, ⟨127, true, (53719/250000)⟩, ⟨579, true, (127459/1000000)⟩, ⟨27, true, (65217/500000)⟩, ⟨17, true, (83071/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [88, 18, 3], ⟨37, true, (64363/200000)⟩⟩, ⟨.polynomial 46, [87, 84, 25], ⟨48, true, (347957/1000000)⟩⟩, ⟨.polynomial 47, [39, 32, 13], ⟨49, true, (85781/200000)⟩⟩, ⟨.polynomial 48, [88, 10, 34], ⟨15, true, (180731/500000)⟩⟩, ⟨.polynomial 49, [37, 87, 20], ⟨58, true, (435921/1000000)⟩⟩, ⟨.polynomial 50, [23, 88, 28], ⟨78, true, (348153/1000000)⟩⟩, ⟨.polynomial 52, [25, 15, 80], ⟨123, true, (380841/1000000)⟩⟩, ⟨.polynomial 53, [26, 29, 10], ⟨237, true, (165703/500000)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (165703/500000)⟩, ⟨123, true, (380841/1000000)⟩, ⟨78, true, (348153/1000000)⟩, ⟨58, true, (435921/1000000)⟩, ⟨15, true, (180731/500000)⟩, ⟨49, true, (85781/200000)⟩, ⟨48, true, (347957/1000000)⟩, ⟨37, true, (64363/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [62, 12, 76], ⟨247, false, (568619/1000000)⟩⟩, ⟨.polynomial 55, [41, 13, 40], ⟨125, true, (453003/1000000)⟩⟩, ⟨.polynomial 56, [90, 89, 26], ⟨258, true, (90829/250000)⟩⟩, ⟨.polynomial 57, [43, 45, 16], ⟨259, true, (83643/200000)⟩⟩, ⟨.polynomial 74, [80, 33, 20], ⟨146, true, (1857/5000)⟩⟩, ⟨.polynomial 58, [81, 33, 79], ⟨148, true, (87853/250000)⟩⟩, ⟨.polynomial 75, [45, 39, 22], ⟨156, true, (82457/250000)⟩⟩, ⟨.polynomial 59, [40, 20, 30], ⟨569, true, (166019/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (166019/500000)⟩, ⟨156, true, (82457/250000)⟩, ⟨148, true, (87853/250000)⟩, ⟨146, true, (1857/5000)⟩, ⟨259, true, (83643/200000)⟩, ⟨258, true, (90829/250000)⟩, ⟨125, true, (453003/1000000)⟩, ⟨247, false, (568619/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [108, 55, 107, 17, 70], ⟨29, true, (26967/250000)⟩⟩, ⟨.polynomial 2, [98, 5, 18, 97, 72], ⟨269, true, (77347/500000)⟩⟩, ⟨.polynomial 62, [20, 40, 99, 22, 9], ⟨126, true, (41773/250000)⟩⟩, ⟨.polynomial 63, [12, 96, 101, 97, 77], ⟨138, true, (4799/40000)⟩⟩, ⟨.polynomial 6, [111, 58, 104, 22, 81], ⟨129, true, (51481/500000)⟩⟩, ⟨.polynomial 7, [21, 88, 105, 97, 81], ⟨139, true, (13029/100000)⟩⟩, ⟨.polynomial 9, [23, 89, 1, 91, 72], ⟨149, true, (100509/1000000)⟩⟩, ⟨.polynomial 65, [51, 30, 95, 29, 25, 108, 75], ⟨47, true, (180811/1000000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (180811/1000000)⟩, ⟨149, true, (100509/1000000)⟩, ⟨139, true, (13029/100000)⟩, ⟨129, true, (51481/500000)⟩, ⟨138, true, (4799/40000)⟩, ⟨126, true, (41773/250000)⟩, ⟨269, true, (77347/500000)⟩, ⟨29, true, (26967/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 76, [100, 107, 9, 111, 98, 19, 83], ⟨356, true, (164703/1000000)⟩⟩, ⟨.polynomial 14, [99, 14, 38, 15, 5, 105, 82], ⟨168, true, (29309/250000)⟩⟩, ⟨.polynomial 18, [54, 100, 106, 104, 107, 102, 82], ⟨456, true, (50141/250000)⟩⟩, ⟨.polynomial 66, [29, 40, 13, 46, 54, 101, 76], ⟨346, true, (152739/1000000)⟩⟩, ⟨.polynomial 20, [117, 96, 113, 106, 27, 100, 89], ⟨357, true, (45441/250000)⟩⟩, ⟨.polynomial 21, [114, 15, 23, 101, 24, 97, 90], ⟨578, true, (77173/500000)⟩⟩, ⟨.polynomial 67, [52, 7, 45, 32, 12, 98, 74], ⟨279, true, (40083/250000)⟩⟩, ⟨.polynomial 68, [123, 15, 28, 111, 14, 4, 84], ⟨56, true, (175883/1000000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (175883/1000000)⟩, ⟨279, true, (40083/250000)⟩, ⟨578, true, (77173/500000)⟩, ⟨357, true, (45441/250000)⟩, ⟨346, true, (152739/1000000)⟩, ⟨456, true, (50141/250000)⟩, ⟨168, true, (29309/250000)⟩, ⟨356, true, (164703/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨56, true, (175883/1000000)⟩, ⟨279, true, (40083/250000)⟩, ⟨578, true, (77173/500000)⟩, ⟨357, true, (45441/250000)⟩, ⟨346, true, (152739/1000000)⟩, ⟨456, true, (50141/250000)⟩, ⟨168, true, (29309/250000)⟩, ⟨356, true, (164703/1000000)⟩, ⟨47, true, (180811/1000000)⟩, ⟨149, true, (100509/1000000)⟩, ⟨139, true, (13029/100000)⟩, ⟨129, true, (51481/500000)⟩, ⟨138, true, (4799/40000)⟩, ⟨126, true, (41773/250000)⟩, ⟨569, true, (166019/500000)⟩, ⟨148, true, (87853/250000)⟩, ⟨146, true, (1857/5000)⟩, ⟨259, true, (83643/200000)⟩, ⟨258, true, (90829/250000)⟩, ⟨247, false, (568619/1000000)⟩, ⟨237, true, (165703/500000)⟩, ⟨78, true, (348153/1000000)⟩, ⟨15, true, (180731/500000)⟩, ⟨48, true, (347957/1000000)⟩, ⟨13, true, (11151/31250)⟩, ⟨249, true, (710831/1000000)⟩, ⟨124, true, (2293/3125)⟩, ⟨367, true, (12669/125000)⟩, ⟨127, true, (53719/250000)⟩, ⟨579, true, (127459/1000000)⟩, ⟨27, true, (65217/500000)⟩, ⟨17, true, (83071/500000)⟩, ⟨378, true, (12931/125000)⟩, ⟨16, true, (10677/62500)⟩, ⟨236, true, (63901/500000)⟩, ⟨245, true, (1203/3125)⟩, ⟨157, true, (1279/12500)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 23, 24, 26, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 44, 46, 51, 60, 63, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [86, 36, 26, 79, 85, 65, 55], ⟨257, true, (140023/1000000)⟩⟩, ⟨.polynomial 69, [36, 60, 64, 29, 18, 63, 48], ⟨157, true, (108019/1000000)⟩⟩, ⟨.polynomial 26, [85, 61, 24, 69, 26, 31, 43], ⟨79, true, (151117/1000000)⟩⟩, ⟨.polynomial 28, [11, 34, 65], ⟨14, true, (439953/1000000)⟩⟩, ⟨.polynomial 70, [83, 35, 2], ⟨15, true, (367161/1000000)⟩⟩, ⟨.polynomial 77, [39, 79, 12], ⟨235, true, (77101/200000)⟩⟩, ⟨.polynomial 31, [40, 19, 74], ⟨123, true, (193947/500000)⟩⟩, ⟨.polynomial 32, [82, 81, 12], ⟨245, true, (96641/250000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (96641/250000)⟩, ⟨123, true, (193947/500000)⟩, ⟨235, true, (77101/200000)⟩, ⟨15, true, (367161/1000000)⟩, ⟨14, true, (439953/1000000)⟩, ⟨79, true, (151117/1000000)⟩, ⟨157, true, (108019/1000000)⟩, ⟨257, true, (140023/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [56, 83, 21], ⟨146, false, (616403/1000000)⟩⟩, ⟨.polynomial 34, [8, 10, 38], ⟨259, true, (213907/500000)⟩⟩, ⟨.polynomial 39, [8, 12, 70], ⟨158, true, (71073/200000)⟩⟩, ⟨.polynomial 40, [34, 69], ⟨248, true, (35127/250000)⟩⟩, ⟨.polynomial 72, [32, 31], ⟨234, true, (147199/1000000)⟩⟩, ⟨.polynomial 73, [8], ⟨13, true, (367161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 18, 94, 96, 93, 17, 79], ⟨567, true, (103071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [71, 83, 48, 97, 38, 86, 30], ⟨468, true, (165339/1000000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (165339/1000000)⟩, ⟨567, true, (103071/1000000)⟩, ⟨13, true, (367161/1000000)⟩, ⟨234, true, (147199/1000000)⟩, ⟨248, true, (35127/250000)⟩, ⟨158, true, (71073/200000)⟩, ⟨259, true, (213907/500000)⟩, ⟨146, false, (616403/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 84, 49, 98, 37, 48, 76], ⟨678, true, (65829/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 15, 48, 96, 103, 9, 43], ⟨247, true, (185079/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 16, 49, 97, 102, 92, 31], ⟨267, true, (1293/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 17, 50, 98, 99, 24, 35], ⟨467, true, (159307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 18, 51, 99, 43, 84, 35], ⟨478, true, (171141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 27, 98, 54, 108, 14, 97], ⟨236, true, (129421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [72, 90, 35, 0, 16, 92], ⟨356, true, (5177/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 91, 36, 1, 41, 92, 12], ⟨568, true, (182539/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (182539/1000000)⟩, ⟨356, true, (5177/31250)⟩, ⟨236, true, (129421/1000000)⟩, ⟨478, true, (171141/1000000)⟩, ⟨467, true, (159307/1000000)⟩, ⟨267, true, (1293/12500)⟩, ⟨247, true, (185079/500000)⟩, ⟨678, true, (65829/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 92, 37, 2, 25, 91, 83], ⟨679, true, (102487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [62, 52, 6, 3, 36, 35, 84], ⟨169, true, (101249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 31, 100, 101, 111, 22, 21], ⟨16, true, (1781/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 43, 40, 102, 103, 98, 39], ⟨368, true, (47931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [76, 90, 56, 10, 76], ⟨127, false, (413337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [77, 91, 57, 11, 16, 101], ⟨347, true, (107177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 92, 58, 12, 106, 101, 42], ⟨378, true, (104391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [79, 93, 59, 13, 23, 97], ⟨457, true, (46587/500000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (46587/500000)⟩, ⟨378, true, (104391/1000000)⟩, ⟨347, true, (107177/500000)⟩, ⟨127, false, (413337/1000000)⟩, ⟨368, true, (47931/500000)⟩, ⟨16, true, (1781/10000)⟩, ⟨169, true, (101249/1000000)⟩, ⟨679, true, (102487/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 94, 60, 14, 57, 41], ⟨479, true, (117869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 95, 61, 15, 23, 96, 94], ⟨579, true, (5141/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [53, 14, 15, 109, 60, 62], ⟨126, true, (1349/8000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [80, 11, 108, 109, 65, 114, 56], ⟨67, true, (32547/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 3, 103, 6, 104, 52, 10], ⟨167, true, (126721/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [77, 3, 104, 40, 23, 32, 115], ⟨17, true, (21707/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 1, 18, 100, 124, 123, 122], ⟨27, true, (65619/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 2, 19, 101, 102, 100, 53], ⟨579, true, (16133/125000)⟩⟩]
def state27 : List Endpoint := [⟨579, true, (16133/125000)⟩, ⟨27, true, (65619/500000)⟩, ⟨17, true, (21707/125000)⟩, ⟨167, true, (126721/1000000)⟩, ⟨67, true, (32547/250000)⟩, ⟨126, true, (1349/8000)⟩, ⟨579, true, (5141/40000)⟩, ⟨479, true, (117869/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨579, true, (16133/125000)⟩, ⟨27, true, (65619/500000)⟩, ⟨17, true, (21707/125000)⟩, ⟨167, true, (126721/1000000)⟩, ⟨67, true, (32547/250000)⟩, ⟨126, true, (1349/8000)⟩, ⟨479, true, (117869/1000000)⟩, ⟨457, true, (46587/500000)⟩, ⟨378, true, (104391/1000000)⟩, ⟨127, false, (413337/1000000)⟩, ⟨368, true, (47931/500000)⟩, ⟨16, true, (1781/10000)⟩, ⟨679, true, (102487/1000000)⟩, ⟨568, true, (182539/1000000)⟩, ⟨356, true, (5177/31250)⟩, ⟨236, true, (129421/1000000)⟩, ⟨478, true, (171141/1000000)⟩, ⟨467, true, (159307/1000000)⟩, ⟨267, true, (1293/12500)⟩, ⟨247, true, (185079/500000)⟩, ⟨678, true, (65829/500000)⟩, ⟨468, true, (165339/1000000)⟩, ⟨567, true, (103071/1000000)⟩, ⟨13, true, (367161/1000000)⟩, ⟨248, true, (35127/250000)⟩, ⟨245, true, (96641/250000)⟩, ⟨79, true, (151117/1000000)⟩, ⟨157, true, (108019/1000000)⟩, ⟨257, true, (140023/1000000)⟩, ⟨56, true, (175883/1000000)⟩, ⟨279, true, (40083/250000)⟩, ⟨578, true, (77173/500000)⟩, ⟨47, true, (180811/1000000)⟩, ⟨149, true, (100509/1000000)⟩, ⟨129, true, (51481/500000)⟩, ⟨124, true, (2293/3125)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 37, 38, 39, 40, 41, 42, 48, 49, 51, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 12, 6, 17, 35, 5, 34], ⟨127, true, (27381/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 60, 32, 28, 15, 67, 11], ⟨367, true, (1589/15625)⟩⟩, ⟨.polynomial 42, [20, 5], ⟨124, true, (737011/1000000)⟩⟩, ⟨.polynomial 43, [21, 15], ⟨249, true, (712777/1000000)⟩⟩, ⟨.polynomial 45, [84, 8, 2], ⟨37, true, (81221/250000)⟩⟩, ⟨.polynomial 46, [83, 80, 26], ⟨48, true, (351339/1000000)⟩⟩, ⟨.polynomial 47, [38, 32, 12], ⟨49, true, (449797/1000000)⟩⟩, ⟨.polynomial 48, [84, 9, 34], ⟨15, true, (14987/40000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (14987/40000)⟩, ⟨49, true, (449797/1000000)⟩, ⟨48, true, (351339/1000000)⟩, ⟨37, true, (81221/250000)⟩, ⟨249, true, (712777/1000000)⟩, ⟨124, true, (737011/1000000)⟩, ⟨367, true, (1589/15625)⟩, ⟨127, true, (27381/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [37, 83, 21], ⟨58, true, (225711/500000)⟩⟩, ⟨.polynomial 50, [13, 84, 29], ⟨78, true, (177423/500000)⟩⟩, ⟨.polynomial 52, [25, 15, 76], ⟨123, true, (195523/500000)⟩⟩, ⟨.polynomial 53, [26, 29, 9], ⟨237, true, (334557/1000000)⟩⟩, ⟨.polynomial 79, [59, 85, 17], ⟨146, false, (61487/100000)⟩⟩, ⟨.polynomial 54, [60, 12, 74], ⟨247, false, (564447/1000000)⟩⟩, ⟨.polynomial 55, [42, 13, 41], ⟨125, true, (46709/100000)⟩⟩, ⟨.polynomial 56, [87, 86, 28], ⟨258, true, (368539/1000000)⟩⟩]
def state29 : List Endpoint := [⟨258, true, (368539/1000000)⟩, ⟨125, true, (46709/100000)⟩, ⟨247, false, (564447/1000000)⟩, ⟨146, false, (61487/100000)⟩, ⟨237, true, (334557/1000000)⟩, ⟨123, true, (195523/500000)⟩, ⟨78, true, (177423/500000)⟩, ⟨58, true, (225711/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [44, 46, 16], ⟨259, true, (429419/1000000)⟩⟩, ⟨.polynomial 74, [78, 34, 20], ⟨146, true, (94757/250000)⟩⟩, ⟨.polynomial 58, [79, 34, 77], ⟨148, true, (357141/1000000)⟩⟩, ⟨.polynomial 75, [46, 41, 22], ⟨156, true, (337811/1000000)⟩⟩, ⟨.polynomial 59, [42, 20, 32], ⟨569, true, (167311/500000)⟩⟩, ⟨.polynomial 60, [105, 55, 104, 17, 68], ⟨29, true, (108403/1000000)⟩⟩, ⟨.polynomial 62, [19, 40, 95, 21, 8], ⟨126, true, (85577/500000)⟩⟩, ⟨.polynomial 80, [96, 53, 19, 41, 9], ⟨269, true, (157039/1000000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (157039/1000000)⟩, ⟨126, true, (85577/500000)⟩, ⟨29, true, (108403/1000000)⟩, ⟨569, true, (167311/500000)⟩, ⟨156, true, (337811/1000000)⟩, ⟨148, true, (357141/1000000)⟩, ⟨146, true, (94757/250000)⟩, ⟨259, true, (429419/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [13, 93, 98, 94, 75], ⟨138, true, (121413/1000000)⟩⟩, ⟨.polynomial 6, [108, 58, 101, 22, 79], ⟨129, true, (1293/12500)⟩⟩, ⟨.polynomial 7, [49, 86, 102, 94, 79], ⟨139, true, (65873/500000)⟩⟩, ⟨.polynomial 81, [46, 85, 57, 88, 36], ⟨479, true, (119359/1000000)⟩⟩, ⟨.polynomial 9, [24, 88, 2, 90, 71], ⟨149, true, (100809/1000000)⟩⟩, ⟨.polynomial 65, [54, 31, 93, 30, 26, 106, 74], ⟨47, true, (185167/1000000)⟩⟩, ⟨.polynomial 76, [98, 105, 10, 109, 96, 21, 82], ⟨356, true, (167603/1000000)⟩⟩, ⟨.polynomial 14, [97, 15, 41, 16, 6, 103, 81], ⟨168, true, (119977/1000000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (119977/1000000)⟩, ⟨356, true, (167603/1000000)⟩, ⟨47, true, (185167/1000000)⟩, ⟨149, true, (100809/1000000)⟩, ⟨479, true, (119359/1000000)⟩, ⟨139, true, (65873/500000)⟩, ⟨129, true, (1293/12500)⟩, ⟨138, true, (121413/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [57, 98, 104, 102, 105, 100, 81], ⟨456, true, (20079/100000)⟩⟩, ⟨.polynomial 66, [30, 43, 14, 48, 57, 99, 75], ⟨346, true, (77661/500000)⟩⟩, ⟨.polynomial 20, [115, 95, 111, 104, 29, 98, 88], ⟨357, true, (182267/1000000)⟩⟩, ⟨.polynomial 21, [112, 16, 25, 99, 26, 96, 89], ⟨578, true, (79033/500000)⟩⟩, ⟨.polynomial 67, [54, 7, 48, 33, 12, 97, 23], ⟨279, true, (163557/1000000)⟩⟩, ⟨.polynomial 68, [121, 16, 30, 109, 15, 4, 83], ⟨56, true, (179073/1000000)⟩⟩, ⟨.polynomial 23, [122, 65, 35, 115, 121, 45, 92], ⟨257, true, (71279/500000)⟩⟩, ⟨.polynomial 69, [64, 97, 101, 38, 22, 100, 85], ⟨157, true, (109821/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (109821/1000000)⟩, ⟨257, true, (71279/500000)⟩, ⟨56, true, (179073/1000000)⟩, ⟨279, true, (163557/1000000)⟩, ⟨578, true, (79033/500000)⟩, ⟨357, true, (182267/1000000)⟩, ⟨346, true, (77661/500000)⟩, ⟨456, true, (20079/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨157, true, (109821/1000000)⟩, ⟨257, true, (71279/500000)⟩, ⟨56, true, (179073/1000000)⟩, ⟨279, true, (163557/1000000)⟩, ⟨578, true, (79033/500000)⟩, ⟨357, true, (182267/1000000)⟩, ⟨346, true, (77661/500000)⟩, ⟨456, true, (20079/100000)⟩, ⟨168, true, (119977/1000000)⟩, ⟨356, true, (167603/1000000)⟩, ⟨47, true, (185167/1000000)⟩, ⟨149, true, (100809/1000000)⟩, ⟨479, true, (119359/1000000)⟩, ⟨139, true, (65873/500000)⟩, ⟨129, true, (1293/12500)⟩, ⟨138, true, (121413/1000000)⟩, ⟨126, true, (85577/500000)⟩, ⟨569, true, (167311/500000)⟩, ⟨148, true, (357141/1000000)⟩, ⟨146, true, (94757/250000)⟩, ⟨258, true, (368539/1000000)⟩, ⟨247, false, (564447/1000000)⟩, ⟨237, true, (334557/1000000)⟩, ⟨78, true, (177423/500000)⟩, ⟨15, true, (14987/40000)⟩, ⟨48, true, (351339/1000000)⟩, ⟨124, true, (737011/1000000)⟩, ⟨367, true, (1589/15625)⟩, ⟨127, true, (27381/125000)⟩, ⟨579, true, (16133/125000)⟩, ⟨27, true, (65619/500000)⟩, ⟨17, true, (21707/125000)⟩, ⟨457, true, (46587/500000)⟩, ⟨378, true, (104391/1000000)⟩, ⟨16, true, (1781/10000)⟩, ⟨236, true, (129421/1000000)⟩, ⟨13, true, (367161/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 26, 28, 30, 32, 34, 37, 38, 39, 40, 41, 42, 47, 48, 51, 55, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [82, 59, 24, 66, 36, 29, 41], ⟨79, true, (154693/1000000)⟩⟩, ⟨.polynomial 28, [11, 32, 63], ⟨14, true, (451823/1000000)⟩⟩, ⟨.polynomial 82, [12, 1, 14], ⟨49, true, (459219/1000000)⟩⟩, ⟨.polynomial 70, [81, 34, 3], ⟨15, true, (376477/1000000)⟩⟩, ⟨.polynomial 31, [39, 20, 71], ⟨123, true, (15743/40000)⟩⟩, ⟨.polynomial 32, [79, 78, 12], ⟨245, true, (38679/100000)⟩⟩, ⟨.polynomial 78, [54, 80, 22], ⟨146, false, (612341/1000000)⟩⟩, ⟨.polynomial 34, [8, 10, 36], ⟨259, true, (435179/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (435179/1000000)⟩, ⟨146, false, (612341/1000000)⟩, ⟨245, true, (38679/100000)⟩, ⟨123, true, (15743/40000)⟩, ⟨15, true, (376477/1000000)⟩, ⟨49, true, (459219/1000000)⟩, ⟨14, true, (451823/1000000)⟩, ⟨79, true, (154693/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [8, 12, 68], ⟨158, true, (360887/1000000)⟩⟩, ⟨.polynomial 40, [34, 67], ⟨248, true, (70937/500000)⟩⟩, ⟨.polynomial 72, [32, 31], ⟨234, true, (74981/500000)⟩⟩, ⟨.polynomial 73, [7], ⟨13, true, (376477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 18, 91, 93, 90, 17, 44], ⟨567, true, (25787/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 80, 47, 94, 38, 83, 31], ⟨468, true, (166623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 81, 48, 95, 37, 47, 74], ⟨678, true, (13297/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 15, 46, 93, 100, 9, 41], ⟨247, true, (3719/10000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (3719/10000)⟩, ⟨678, true, (13297/100000)⟩, ⟨468, true, (166623/1000000)⟩, ⟨567, true, (25787/250000)⟩, ⟨13, true, (376477/1000000)⟩, ⟨234, true, (74981/500000)⟩, ⟨248, true, (70937/500000)⟩, ⟨158, true, (360887/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 16, 47, 94, 99, 89, 32], ⟨267, true, (26003/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 17, 48, 95, 96, 24, 36], ⟨467, true, (80833/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 18, 49, 96, 43, 82, 36], ⟨478, true, (173207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 27, 95, 53, 105, 14, 94], ⟨236, true, (130123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 87, 36, 0, 40, 88, 11], ⟨568, true, (92321/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 88, 37, 1, 24, 87, 80], ⟨679, true, (51471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [59, 49, 5, 2, 36, 35, 81], ⟨169, true, (10163/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 30, 96, 97, 107, 21, 19], ⟨16, true, (181003/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (181003/1000000)⟩, ⟨169, true, (10163/100000)⟩, ⟨679, true, (51471/500000)⟩, ⟨568, true, (92321/500000)⟩, ⟨236, true, (130123/1000000)⟩, ⟨478, true, (173207/1000000)⟩, ⟨467, true, (80833/500000)⟩, ⟨267, true, (26003/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 43, 40, 98, 99, 94, 39], ⟨368, true, (48007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 87, 53, 9, 73], ⟨127, false, (82319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 88, 54, 10, 15, 97], ⟨347, true, (107791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 89, 55, 11, 102, 97, 42], ⟨378, true, (21011/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [76, 90, 56, 12, 22, 93], ⟨457, true, (23361/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 91, 57, 13, 21, 92, 90], ⟨579, true, (64653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [51, 12, 13, 104, 56, 58], ⟨126, true, (171901/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [76, 10, 103, 104, 61, 109, 54], ⟨67, true, (65611/500000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (65611/500000)⟩, ⟨126, true, (171901/1000000)⟩, ⟨579, true, (64653/500000)⟩, ⟨457, true, (23361/250000)⟩, ⟨378, true, (21011/200000)⟩, ⟨347, true, (107791/500000)⟩, ⟨127, false, (82319/200000)⟩, ⟨368, true, (48007/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 44, 98, 5, 99, 51, 9], ⟨167, true, (63849/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [73, 3, 99, 38, 21, 29, 110], ⟨17, true, (176691/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 1, 16, 96, 119, 118, 117], ⟨27, true, (32947/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 2, 17, 97, 98, 96, 52], ⟨579, true, (4053/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [74, 14, 48, 18, 62, 5, 50], ⟨127, true, (221137/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [76, 97, 41, 37, 46, 104, 12], ⟨367, true, (20389/200000)⟩⟩, ⟨.polynomial 42, [21, 5], ⟨124, true, (2308/3125)⟩⟩, ⟨.polynomial 43, [22, 17], ⟨249, true, (178451/250000)⟩⟩]
def state37 : List Endpoint := [⟨249, true, (178451/250000)⟩, ⟨124, true, (2308/3125)⟩, ⟨367, true, (20389/200000)⟩, ⟨127, true, (221137/1000000)⟩, ⟨579, true, (4053/31250)⟩, ⟨27, true, (32947/250000)⟩, ⟨17, true, (176691/1000000)⟩, ⟨167, true, (63849/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨249, true, (178451/250000)⟩, ⟨124, true, (2308/3125)⟩, ⟨367, true, (20389/200000)⟩, ⟨127, true, (221137/1000000)⟩, ⟨579, true, (4053/31250)⟩, ⟨27, true, (32947/250000)⟩, ⟨17, true, (176691/1000000)⟩, ⟨167, true, (63849/500000)⟩, ⟨67, true, (65611/500000)⟩, ⟨126, true, (171901/1000000)⟩, ⟨457, true, (23361/250000)⟩, ⟨378, true, (21011/200000)⟩, ⟨127, false, (82319/200000)⟩, ⟨368, true, (48007/500000)⟩, ⟨16, true, (181003/1000000)⟩, ⟨679, true, (51471/500000)⟩, ⟨568, true, (92321/500000)⟩, ⟨236, true, (130123/1000000)⟩, ⟨478, true, (173207/1000000)⟩, ⟨467, true, (80833/500000)⟩, ⟨267, true, (26003/250000)⟩, ⟨247, true, (3719/10000)⟩, ⟨678, true, (13297/100000)⟩, ⟨468, true, (166623/1000000)⟩, ⟨567, true, (25787/250000)⟩, ⟨13, true, (376477/1000000)⟩, ⟨248, true, (70937/500000)⟩, ⟨245, true, (38679/100000)⟩, ⟨49, true, (459219/1000000)⟩, ⟨157, true, (109821/1000000)⟩, ⟨257, true, (71279/500000)⟩, ⟨56, true, (179073/1000000)⟩, ⟨279, true, (163557/1000000)⟩, ⟨149, true, (100809/1000000)⟩, ⟨129, true, (1293/12500)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 37, 40, 41, 42, 43, 51, 54, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [79, 8, 2], ⟨37, true, (326167/1000000)⟩⟩, ⟨.polynomial 46, [78, 75, 24], ⟨48, true, (352623/1000000)⟩⟩, ⟨.polynomial 48, [78, 8, 31], ⟨15, true, (47439/125000)⟩⟩, ⟨.polynomial 49, [34, 77, 19], ⟨58, true, (91343/200000)⟩⟩, ⟨.polynomial 50, [12, 78, 26], ⟨78, true, (44649/125000)⟩⟩, ⟨.polynomial 52, [22, 14, 70], ⟨123, true, (24689/62500)⟩⟩, ⟨.polynomial 53, [23, 26, 8], ⟨237, true, (4201/12500)⟩⟩, ⟨.polynomial 79, [53, 79, 16], ⟨146, false, (305797/500000)⟩⟩]
def state38 : List Endpoint := [⟨146, false, (305797/500000)⟩, ⟨237, true, (4201/12500)⟩, ⟨123, true, (24689/62500)⟩, ⟨78, true, (44649/125000)⟩, ⟨58, true, (91343/200000)⟩, ⟨15, true, (47439/125000)⟩, ⟨48, true, (352623/1000000)⟩, ⟨37, true, (326167/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [54, 11, 68], ⟨247, false, (281179/500000)⟩⟩, ⟨.polynomial 55, [39, 12, 38], ⟨125, true, (118379/250000)⟩⟩, ⟨.polynomial 56, [81, 80, 26], ⟨258, true, (185321/500000)⟩⟩, ⟨.polynomial 57, [41, 43, 15], ⟨259, true, (435811/1000000)⟩⟩, ⟨.polynomial 74, [72, 31, 19], ⟨146, true, (95591/250000)⟩⟩, ⟨.polynomial 58, [73, 31, 71], ⟨148, true, (359207/1000000)⟩⟩, ⟨.polynomial 75, [43, 38, 21], ⟨156, true, (340667/1000000)⟩⟩, ⟨.polynomial 59, [39, 19, 30], ⟨569, true, (167893/500000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (167893/500000)⟩, ⟨156, true, (340667/1000000)⟩, ⟨148, true, (359207/1000000)⟩, ⟨146, true, (95591/250000)⟩, ⟨259, true, (435811/1000000)⟩, ⟨258, true, (185321/500000)⟩, ⟨125, true, (118379/250000)⟩, ⟨247, false, (281179/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [99, 50, 98, 16, 62], ⟨29, true, (13583/125000)⟩⟩, ⟨.polynomial 62, [18, 37, 89, 20, 8], ⟨126, true, (43293/250000)⟩⟩, ⟨.polynomial 80, [90, 50, 18, 38, 9], ⟨269, true, (159071/1000000)⟩⟩, ⟨.polynomial 63, [13, 87, 92, 88, 69], ⟨138, true, (60987/500000)⟩⟩, ⟨.polynomial 6, [102, 53, 95, 21, 73], ⟨129, true, (25917/250000)⟩⟩, ⟨.polynomial 7, [46, 80, 96, 88, 73], ⟨139, true, (66529/500000)⟩⟩, ⟨.polynomial 81, [43, 79, 54, 82, 34], ⟨479, true, (60493/500000)⟩⟩, ⟨.polynomial 9, [23, 82, 2, 84, 65], ⟨149, true, (25241/250000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (25241/250000)⟩, ⟨479, true, (60493/500000)⟩, ⟨139, true, (66529/500000)⟩, ⟨129, true, (25917/250000)⟩, ⟨138, true, (60987/500000)⟩, ⟨269, true, (159071/1000000)⟩, ⟨126, true, (43293/250000)⟩, ⟨29, true, (13583/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 65, [51, 30, 87, 29, 25, 100, 68], ⟨47, true, (37381/200000)⟩⟩, ⟨.polynomial 76, [92, 99, 10, 103, 90, 21, 76], ⟨356, true, (16861/100000)⟩⟩, ⟨.polynomial 14, [91, 15, 39, 16, 6, 97, 75], ⟨168, true, (6061/50000)⟩⟩, ⟨.polynomial 18, [54, 92, 98, 96, 99, 94, 75], ⟨456, true, (100411/500000)⟩⟩, ⟨.polynomial 66, [29, 41, 14, 45, 54, 93, 69], ⟨346, true, (78203/500000)⟩⟩, ⟨.polynomial 20, [109, 89, 105, 98, 28, 92, 82], ⟨357, true, (91239/500000)⟩⟩, ⟨.polynomial 21, [106, 16, 25, 93, 26, 90, 83], ⟨578, true, (159359/1000000)⟩⟩, ⟨.polynomial 67, [51, 7, 46, 32, 12, 91, 23], ⟨279, true, (165671/1000000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (165671/1000000)⟩, ⟨578, true, (159359/1000000)⟩, ⟨357, true, (91239/500000)⟩, ⟨346, true, (78203/500000)⟩, ⟨456, true, (100411/500000)⟩, ⟨168, true, (6061/50000)⟩, ⟨356, true, (16861/100000)⟩, ⟨47, true, (37381/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [115, 16, 60, 103, 15, 4, 77], ⟨56, true, (180507/1000000)⟩⟩, ⟨.polynomial 23, [116, 62, 34, 109, 115, 43, 86], ⟨257, true, (2869/20000)⟩⟩, ⟨.polynomial 69, [61, 91, 95, 37, 22, 94, 79], ⟨157, true, (22149/200000)⟩⟩, ⟨.polynomial 26, [115, 92, 32, 99, 60, 39, 74], ⟨79, true, (3137/20000)⟩⟩, ⟨.polynomial 28, [11, 42, 96], ⟨14, true, (114149/250000)⟩⟩, ⟨.polynomial 82, [12, 1, 14], ⟨49, true, (464741/1000000)⟩⟩, ⟨.polynomial 70, [114, 44, 3], ⟨15, true, (95109/250000)⟩⟩, ⟨.polynomial 31, [56, 21, 104], ⟨123, true, (79259/200000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (79259/200000)⟩, ⟨15, true, (95109/250000)⟩, ⟨49, true, (464741/1000000)⟩, ⟨14, true, (114149/250000)⟩, ⟨79, true, (3137/20000)⟩, ⟨157, true, (22149/200000)⟩, ⟨257, true, (2869/20000)⟩, ⟨56, true, (180507/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨123, true, (79259/200000)⟩, ⟨15, true, (95109/250000)⟩, ⟨49, true, (464741/1000000)⟩, ⟨14, true, (114149/250000)⟩, ⟨157, true, (22149/200000)⟩, ⟨257, true, (2869/20000)⟩, ⟨56, true, (180507/1000000)⟩, ⟨279, true, (165671/1000000)⟩, ⟨578, true, (159359/1000000)⟩, ⟨357, true, (91239/500000)⟩, ⟨346, true, (78203/500000)⟩, ⟨456, true, (100411/500000)⟩, ⟨168, true, (6061/50000)⟩, ⟨356, true, (16861/100000)⟩, ⟨149, true, (25241/250000)⟩, ⟨479, true, (60493/500000)⟩, ⟨139, true, (66529/500000)⟩, ⟨129, true, (25917/250000)⟩, ⟨138, true, (60987/500000)⟩, ⟨126, true, (43293/250000)⟩, ⟨569, true, (167893/500000)⟩, ⟨148, true, (359207/1000000)⟩, ⟨146, true, (95591/250000)⟩, ⟨258, true, (185321/500000)⟩, ⟨247, false, (281179/500000)⟩, ⟨237, true, (4201/12500)⟩, ⟨78, true, (44649/125000)⟩, ⟨48, true, (352623/1000000)⟩, ⟨124, true, (2308/3125)⟩, ⟨367, true, (20389/200000)⟩, ⟨127, true, (221137/1000000)⟩, ⟨579, true, (4053/31250)⟩, ⟨27, true, (32947/250000)⟩, ⟨17, true, (176691/1000000)⟩, ⟨457, true, (23361/250000)⟩, ⟨378, true, (21011/200000)⟩, ⟨16, true, (181003/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (62357/100000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 26, 27, 29, 31, 33, 35, 38, 41, 42, 43, 44, 45, 46, 50, 51, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [74, 73, 11], ⟨245, true, (193411/500000)⟩⟩, ⟨.polynomial 78, [49, 75, 20], ⟨146, false, (610323/1000000)⟩⟩, ⟨.polynomial 39, [6, 10, 62], ⟨158, true, (11347/31250)⟩⟩, ⟨.polynomial 40, [30, 61], ⟨248, true, (142393/1000000)⟩⟩, ⟨.polynomial 72, [29, 28], ⟨234, true, (151331/1000000)⟩⟩, ⟨.polynomial 73, [6], ⟨13, true, (95109/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 16, 85, 87, 84, 15, 40], ⟨567, true, (103203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 74, 43, 88, 34, 77, 28], ⟨468, true, (33419/200000)⟩⟩]
def state43 : List Endpoint := [⟨468, true, (33419/200000)⟩, ⟨567, true, (103203/1000000)⟩, ⟨13, true, (95109/250000)⟩, ⟨234, true, (151331/1000000)⟩, ⟨248, true, (142393/1000000)⟩, ⟨158, true, (11347/31250)⟩, ⟨146, false, (610323/1000000)⟩, ⟨245, true, (193411/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 75, 44, 89, 34, 43, 68], ⟨678, true, (133533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 13, 42, 87, 94, 8, 37], ⟨247, true, (372623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 14, 43, 88, 93, 83, 29], ⟨267, true, (104297/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 15, 44, 89, 90, 22, 33], ⟨467, true, (2033/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 16, 45, 90, 39, 76, 33], ⟨478, true, (6963/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 25, 89, 49, 99, 13, 88], ⟨236, true, (130459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [64, 81, 33, 0, 37, 82, 11], ⟨568, true, (185513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 82, 34, 1, 22, 81, 74], ⟨679, true, (2581/25000)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (2581/25000)⟩, ⟨568, true, (185513/1000000)⟩, ⟨236, true, (130459/1000000)⟩, ⟨478, true, (6963/40000)⟩, ⟨467, true, (2033/12500)⟩, ⟨267, true, (104297/1000000)⟩, ⟨247, true, (372623/1000000)⟩, ⟨678, true, (133533/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [53, 45, 5, 2, 33, 32, 75], ⟨169, true, (4077/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 28, 90, 91, 101, 20, 18], ⟨16, true, (182199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 40, 37, 92, 93, 88, 36], ⟨368, true, (48037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 81, 49, 9, 67], ⟨127, false, (51359/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 82, 50, 10, 15, 91], ⟨347, true, (54029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 83, 51, 11, 96, 91, 39], ⟨378, true, (105317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [70, 84, 52, 12, 21, 87], ⟨457, true, (93549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [47, 11, 12, 97, 51, 53], ⟨126, true, (86773/500000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (86773/500000)⟩, ⟨457, true, (93549/1000000)⟩, ⟨378, true, (105317/1000000)⟩, ⟨347, true, (54029/250000)⟩, ⟨127, false, (51359/125000)⟩, ⟨368, true, (48037/500000)⟩, ⟨16, true, (182199/1000000)⟩, ⟨169, true, (4077/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [69, 9, 96, 97, 56, 102, 50], ⟨67, true, (32913/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 40, 91, 4, 92, 47, 8], ⟨167, true, (801/6250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 57, 92, 35, 20, 27, 103], ⟨17, true, (178009/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 15, 89, 112, 111, 110], ⟨27, true, (132057/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 16, 90, 91, 89, 48], ⟨579, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [67, 13, 44, 17, 57, 5, 46], ⟨127, true, (11117/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 90, 38, 34, 43, 97, 11], ⟨367, true, (102071/1000000)⟩⟩, ⟨.polynomial 42, [20, 5], ⟨124, true, (739307/1000000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (739307/1000000)⟩, ⟨367, true, (102071/1000000)⟩, ⟨127, true, (11117/50000)⟩, ⟨579, true, (25999/200000)⟩, ⟨27, true, (132057/1000000)⟩, ⟨17, true, (178009/1000000)⟩, ⟨167, true, (801/6250)⟩, ⟨67, true, (32913/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨124, true, (739307/1000000)⟩, ⟨367, true, (102071/1000000)⟩, ⟨127, true, (11117/50000)⟩, ⟨579, true, (25999/200000)⟩, ⟨27, true, (132057/1000000)⟩, ⟨17, true, (178009/1000000)⟩, ⟨167, true, (801/6250)⟩, ⟨67, true, (32913/250000)⟩, ⟨126, true, (86773/500000)⟩, ⟨457, true, (93549/1000000)⟩, ⟨378, true, (105317/1000000)⟩, ⟨127, false, (51359/125000)⟩, ⟨368, true, (48037/500000)⟩, ⟨16, true, (182199/1000000)⟩, ⟨679, true, (2581/25000)⟩, ⟨568, true, (185513/1000000)⟩, ⟨236, true, (130459/1000000)⟩, ⟨478, true, (6963/40000)⟩, ⟨467, true, (2033/12500)⟩, ⟨267, true, (104297/1000000)⟩, ⟨247, true, (372623/1000000)⟩, ⟨678, true, (133533/1000000)⟩, ⟨468, true, (33419/200000)⟩, ⟨567, true, (103203/1000000)⟩, ⟨13, true, (95109/250000)⟩, ⟨248, true, (142393/1000000)⟩, ⟨245, true, (193411/500000)⟩, ⟨49, true, (464741/1000000)⟩, ⟨157, true, (22149/200000)⟩, ⟨257, true, (2869/20000)⟩, ⟨56, true, (180507/1000000)⟩, ⟨279, true, (165671/1000000)⟩, ⟨149, true, (25241/250000)⟩, ⟨129, true, (25917/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 34, 36, 37, 38, 39, 46, 49, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [19, 14], ⟨249, true, (714387/1000000)⟩⟩, ⟨.polynomial 45, [78, 8, 2], ⟨37, true, (326723/1000000)⟩⟩, ⟨.polynomial 46, [77, 74, 24], ⟨48, true, (70619/200000)⟩⟩, ⟨.polynomial 48, [77, 8, 31], ⟨15, true, (190877/500000)⟩⟩, ⟨.polynomial 49, [34, 76, 19], ⟨58, true, (22951/50000)⟩⟩, ⟨.polynomial 50, [12, 77, 26], ⟨78, true, (71637/200000)⟩⟩, ⟨.polynomial 52, [22, 14, 69], ⟨123, true, (79401/200000)⟩⟩, ⟨.polynomial 53, [23, 26, 8], ⟨237, true, (336827/1000000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (336827/1000000)⟩, ⟨123, true, (79401/200000)⟩, ⟨78, true, (71637/200000)⟩, ⟨58, true, (22951/50000)⟩, ⟨15, true, (190877/500000)⟩, ⟨48, true, (70619/200000)⟩, ⟨37, true, (326723/1000000)⟩, ⟨249, true, (714387/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 79, [52, 78, 16], ⟨146, false, (609949/1000000)⟩⟩, ⟨.polynomial 54, [53, 11, 67], ⟨247, false, (112231/200000)⟩⟩, ⟨.polynomial 55, [39, 12, 38], ⟨125, true, (95307/200000)⟩⟩, ⟨.polynomial 56, [80, 79, 26], ⟨258, true, (371513/1000000)⟩⟩, ⟨.polynomial 57, [41, 43, 15], ⟨259, true, (109779/250000)⟩⟩, ⟨.polynomial 74, [71, 31, 19], ⟨146, true, (1919/5000)⟩⟩, ⟨.polynomial 58, [72, 31, 70], ⟨148, true, (14403/40000)⟩⟩, ⟨.polynomial 75, [43, 38, 21], ⟨156, true, (85527/250000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (85527/250000)⟩, ⟨148, true, (14403/40000)⟩, ⟨146, true, (1919/5000)⟩, ⟨259, true, (109779/250000)⟩, ⟨258, true, (371513/1000000)⟩, ⟨125, true, (95307/200000)⟩, ⟨247, false, (112231/200000)⟩, ⟨146, false, (609949/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [39, 19, 30], ⟨569, true, (168219/500000)⟩⟩, ⟨.polynomial 60, [98, 50, 97, 16, 61], ⟨29, true, (54399/500000)⟩⟩, ⟨.polynomial 62, [18, 37, 88, 20, 8], ⟨126, true, (10891/62500)⟩⟩, ⟨.polynomial 80, [89, 50, 18, 38, 9], ⟨269, true, (160233/1000000)⟩⟩, ⟨.polynomial 63, [13, 86, 91, 87, 68], ⟨138, true, (122253/1000000)⟩⟩, ⟨.polynomial 6, [101, 53, 94, 21, 72], ⟨129, true, (5189/50000)⟩⟩, ⟨.polynomial 7, [46, 79, 95, 87, 72], ⟨139, true, (8351/62500)⟩⟩, ⟨.polynomial 81, [43, 78, 54, 81, 34], ⟨479, true, (121841/1000000)⟩⟩]
def state49 : List Endpoint := [⟨479, true, (121841/1000000)⟩, ⟨139, true, (8351/62500)⟩, ⟨129, true, (5189/50000)⟩, ⟨138, true, (122253/1000000)⟩, ⟨269, true, (160233/1000000)⟩, ⟨126, true, (10891/62500)⟩, ⟨29, true, (54399/500000)⟩, ⟨569, true, (168219/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [23, 81, 2, 83, 64], ⟨149, true, (2021/20000)⟩⟩, ⟨.polynomial 65, [51, 30, 86, 29, 25, 99, 67], ⟨47, true, (93829/500000)⟩⟩, ⟨.polynomial 76, [91, 98, 10, 102, 89, 21, 75], ⟨356, true, (169073/1000000)⟩⟩, ⟨.polynomial 14, [90, 15, 39, 16, 6, 96, 74], ⟨168, true, (24357/200000)⟩⟩, ⟨.polynomial 18, [54, 91, 97, 95, 98, 93, 74], ⟨456, true, (200827/1000000)⟩⟩, ⟨.polynomial 66, [29, 41, 14, 45, 54, 92, 68], ⟨346, true, (78441/500000)⟩⟩, ⟨.polynomial 20, [108, 88, 104, 97, 28, 91, 81], ⟨357, true, (182569/1000000)⟩⟩, ⟨.polynomial 21, [105, 16, 25, 92, 26, 89, 82], ⟨578, true, (79957/500000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (79957/500000)⟩, ⟨357, true, (182569/1000000)⟩, ⟨346, true, (78441/500000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨168, true, (24357/200000)⟩, ⟨356, true, (169073/1000000)⟩, ⟨47, true, (93829/500000)⟩, ⟨149, true, (2021/20000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [51, 7, 46, 32, 12, 90, 23], ⟨279, true, (41711/250000)⟩⟩, ⟨.polynomial 68, [114, 16, 60, 102, 15, 4, 76], ⟨56, true, (45333/250000)⟩⟩, ⟨.polynomial 23, [115, 62, 34, 108, 114, 43, 85], ⟨257, true, (143897/1000000)⟩⟩, ⟨.polynomial 69, [61, 90, 94, 37, 22, 93, 78], ⟨157, true, (111227/1000000)⟩⟩, ⟨.polynomial 26, [114, 91, 32, 98, 60, 39, 73], ⟨79, true, (157803/1000000)⟩⟩, ⟨.polynomial 28, [11, 42, 95], ⟨14, true, (458667/1000000)⟩⟩, ⟨.polynomial 82, [12, 1, 14], ⟨49, true, (233651/500000)⟩⟩, ⟨.polynomial 70, [113, 44, 3], ⟨15, true, (95559/250000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (95559/250000)⟩, ⟨49, true, (233651/500000)⟩, ⟨14, true, (458667/1000000)⟩, ⟨79, true, (157803/1000000)⟩, ⟨157, true, (111227/1000000)⟩, ⟨257, true, (143897/1000000)⟩, ⟨56, true, (45333/250000)⟩, ⟨279, true, (41711/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨15, true, (95559/250000)⟩, ⟨49, true, (233651/500000)⟩, ⟨14, true, (458667/1000000)⟩, ⟨157, true, (111227/1000000)⟩, ⟨257, true, (143897/1000000)⟩, ⟨56, true, (45333/250000)⟩, ⟨279, true, (41711/250000)⟩, ⟨578, true, (79957/500000)⟩, ⟨357, true, (182569/1000000)⟩, ⟨346, true, (78441/500000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨168, true, (24357/200000)⟩, ⟨356, true, (169073/1000000)⟩, ⟨149, true, (2021/20000)⟩, ⟨479, true, (121841/1000000)⟩, ⟨139, true, (8351/62500)⟩, ⟨129, true, (5189/50000)⟩, ⟨138, true, (122253/1000000)⟩, ⟨126, true, (10891/62500)⟩, ⟨569, true, (168219/500000)⟩, ⟨148, true, (14403/40000)⟩, ⟨146, true, (1919/5000)⟩, ⟨258, true, (371513/1000000)⟩, ⟨247, false, (112231/200000)⟩, ⟨237, true, (336827/1000000)⟩, ⟨78, true, (71637/200000)⟩, ⟨48, true, (70619/200000)⟩, ⟨249, true, (714387/1000000)⟩, ⟨124, true, (739307/1000000)⟩, ⟨367, true, (102071/1000000)⟩, ⟨127, true, (11117/50000)⟩, ⟨579, true, (25999/200000)⟩, ⟨27, true, (132057/1000000)⟩, ⟨17, true, (178009/1000000)⟩, ⟨457, true, (93549/1000000)⟩, ⟨378, true, (105317/1000000)⟩, ⟨16, true, (182199/1000000)⟩, ⟨679, true, (2581/25000)⟩, ⟨236, true, (130459/1000000)⟩, ⟨467, true, (2033/12500)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 25, 26, 28, 30, 32, 34, 37, 39, 40, 41, 42, 43, 44, 45, 49, 50, 53, 54, 56, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [38, 18, 69], ⟨123, true, (79543/200000)⟩⟩, ⟨.polynomial 32, [77, 76, 11], ⟨245, true, (386827/1000000)⟩⟩, ⟨.polynomial 78, [52, 78, 20], ⟨146, false, (609239/1000000)⟩⟩, ⟨.polynomial 38, [42, 17, 40], ⟨469, true, (387721/1000000)⟩⟩, ⟨.polynomial 39, [7, 11, 66], ⟨158, true, (364141/1000000)⟩⟩, ⟨.polynomial 40, [31, 65], ⟨248, true, (142583/1000000)⟩⟩, ⟨.polynomial 72, [30, 29], ⟨234, true, (2376/15625)⟩⟩, ⟨.polynomial 73, [7], ⟨13, true, (95559/250000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (95559/250000)⟩, ⟨234, true, (2376/15625)⟩, ⟨248, true, (142583/1000000)⟩, ⟨158, true, (364141/1000000)⟩, ⟨469, true, (387721/1000000)⟩, ⟨146, false, (609239/1000000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨123, true, (79543/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 17, 89, 91, 88, 16, 42], ⟨567, true, (4129/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 78, 45, 92, 35, 81, 29], ⟨468, true, (41821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 79, 46, 93, 35, 45, 72], ⟨678, true, (133767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 14, 44, 91, 98, 9, 39], ⟨247, true, (74589/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 15, 45, 92, 97, 87, 30], ⟨267, true, (104449/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 16, 46, 93, 94, 23, 34], ⟨467, true, (163059/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 17, 47, 94, 40, 80, 34], ⟨478, true, (174467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 26, 93, 51, 103, 14, 92], ⟨236, true, (65317/500000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (65317/500000)⟩, ⟨478, true, (174467/1000000)⟩, ⟨467, true, (163059/1000000)⟩, ⟨267, true, (104449/1000000)⟩, ⟨247, true, (74589/200000)⟩, ⟨678, true, (133767/1000000)⟩, ⟨468, true, (41821/250000)⟩, ⟨567, true, (4129/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 85, 34, 0, 38, 86, 11], ⟨568, true, (185913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 86, 35, 1, 23, 85, 78], ⟨679, true, (20681/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [58, 47, 5, 2, 34, 33, 79], ⟨169, true, (20411/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 29, 94, 95, 105, 21, 19], ⟨16, true, (18273/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 41, 38, 96, 97, 92, 37], ⟨368, true, (96103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [71, 85, 51, 9, 71], ⟨127, false, (8211/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 86, 52, 10, 15, 95], ⟨347, true, (108183/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 87, 53, 11, 100, 95, 40], ⟨378, true, (105447/1000000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (105447/1000000)⟩, ⟨347, true, (108183/500000)⟩, ⟨127, false, (8211/20000)⟩, ⟨368, true, (96103/1000000)⟩, ⟨16, true, (18273/100000)⟩, ⟨169, true, (20411/200000)⟩, ⟨679, true, (20681/200000)⟩, ⟨568, true, (185913/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [74, 88, 54, 12, 22, 91], ⟨457, true, (18719/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [48, 11, 12, 101, 53, 55], ⟨126, true, (174457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 12, 13, 102, 53, 32], ⟨269, true, (160621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [76, 23, 0, 103, 76], ⟨469, false, (311437/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [75, 11, 102, 103, 60, 108, 53], ⟨67, true, (32961/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 43, 97, 6, 98, 50, 10], ⟨167, true, (3209/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [72, 61, 98, 38, 22, 30, 109], ⟨17, true, (5583/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [28, 1, 17, 95, 118, 117, 116], ⟨27, true, (33047/250000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (33047/250000)⟩, ⟨17, true, (5583/31250)⟩, ⟨167, true, (3209/25000)⟩, ⟨67, true, (32961/250000)⟩, ⟨469, false, (311437/500000)⟩, ⟨269, true, (160621/1000000)⟩, ⟨126, true, (174457/1000000)⟩, ⟨457, true, (18719/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨27, true, (33047/250000)⟩, ⟨17, true, (5583/31250)⟩, ⟨167, true, (3209/25000)⟩, ⟨67, true, (32961/250000)⟩, ⟨469, false, (311437/500000)⟩, ⟨126, true, (174457/1000000)⟩, ⟨457, true, (18719/200000)⟩, ⟨378, true, (105447/1000000)⟩, ⟨127, false, (8211/20000)⟩, ⟨368, true, (96103/1000000)⟩, ⟨16, true, (18273/100000)⟩, ⟨679, true, (20681/200000)⟩, ⟨568, true, (185913/1000000)⟩, ⟨236, true, (65317/500000)⟩, ⟨478, true, (174467/1000000)⟩, ⟨467, true, (163059/1000000)⟩, ⟨267, true, (104449/1000000)⟩, ⟨247, true, (74589/200000)⟩, ⟨678, true, (133767/1000000)⟩, ⟨468, true, (41821/250000)⟩, ⟨567, true, (4129/40000)⟩, ⟨13, true, (95559/250000)⟩, ⟨248, true, (142583/1000000)⟩, ⟨146, false, (609239/1000000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨49, true, (233651/500000)⟩, ⟨157, true, (111227/1000000)⟩, ⟨257, true, (143897/1000000)⟩, ⟨56, true, (45333/250000)⟩, ⟨279, true, (41711/250000)⟩, ⟨578, true, (79957/500000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨356, true, (169073/1000000)⟩, ⟨149, true, (2021/20000)⟩, ⟨479, true, (121841/1000000)⟩, ⟨129, true, (5189/50000)⟩, ⟨569, true, (168219/500000)⟩, ⟨124, true, (739307/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 33, 35, 36, 37, 38, 39, 42, 44, 45, 46, 48, 51, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 2, 15, 62, 63, 61, 36], ⟨579, true, (1627/12500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 12, 35, 16, 38, 6, 36], ⟨127, true, (22311/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 62, 32, 28, 34, 69, 11], ⟨367, true, (10213/100000)⟩⟩, ⟨.polynomial 42, [19, 5], ⟨124, true, (739659/1000000)⟩⟩, ⟨.polynomial 43, [20, 15], ⟨249, true, (44669/62500)⟩⟩, ⟨.polynomial 45, [86, 8, 2], ⟨37, true, (163487/500000)⟩⟩, ⟨.polynomial 46, [85, 82, 25], ⟨48, true, (88321/250000)⟩⟩, ⟨.polynomial 48, [85, 8, 33], ⟨15, true, (382883/1000000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (382883/1000000)⟩, ⟨48, true, (88321/250000)⟩, ⟨37, true, (163487/500000)⟩, ⟨249, true, (44669/62500)⟩, ⟨124, true, (739659/1000000)⟩, ⟨367, true, (10213/100000)⟩, ⟨127, true, (22311/100000)⟩, ⟨579, true, (1627/12500)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [36, 84, 20], ⟨58, true, (92049/200000)⟩⟩, ⟨.polynomial 50, [12, 85, 27], ⟨78, true, (358611/1000000)⟩⟩, ⟨.polynomial 52, [23, 15, 77], ⟨123, true, (398091/1000000)⟩⟩, ⟨.polynomial 53, [24, 27, 8], ⟨237, true, (337213/1000000)⟩⟩, ⟨.polynomial 79, [60, 86, 17], ⟨146, false, (304519/500000)⟩⟩, ⟨.polynomial 54, [61, 11, 75], ⟨247, false, (112077/200000)⟩⟩, ⟨.polynomial 55, [41, 12, 40], ⟨125, true, (239117/500000)⟩⟩, ⟨.polynomial 56, [88, 87, 27], ⟨258, true, (371913/1000000)⟩⟩]
def state57 : List Endpoint := [⟨258, true, (371913/1000000)⟩, ⟨125, true, (239117/500000)⟩, ⟨247, false, (112077/200000)⟩, ⟨146, false, (304519/500000)⟩, ⟨237, true, (337213/1000000)⟩, ⟨123, true, (398091/1000000)⟩, ⟨78, true, (358611/1000000)⟩, ⟨58, true, (92049/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [43, 45, 15], ⟨259, true, (440901/1000000)⟩⟩, ⟨.polynomial 74, [79, 32, 19], ⟨146, true, (384419/1000000)⟩⟩, ⟨.polynomial 58, [80, 32, 78], ⟨148, true, (360467/1000000)⟩⟩, ⟨.polynomial 75, [45, 39, 21], ⟨156, true, (85703/250000)⟩⟩, ⟨.polynomial 59, [40, 19, 31], ⟨569, true, (33679/100000)⟩⟩, ⟨.polynomial 60, [106, 56, 105, 16, 69], ⟨29, true, (108867/1000000)⟩⟩, ⟨.polynomial 62, [18, 38, 96, 20, 8], ⟨126, true, (17489/100000)⟩⟩, ⟨.polynomial 80, [97, 52, 18, 39, 9], ⟨269, true, (160901/1000000)⟩⟩]
def state58 : List Endpoint := [⟨269, true, (160901/1000000)⟩, ⟨126, true, (17489/100000)⟩, ⟨29, true, (108867/1000000)⟩, ⟨569, true, (33679/100000)⟩, ⟨156, true, (85703/250000)⟩, ⟨148, true, (360467/1000000)⟩, ⟨146, true, (384419/1000000)⟩, ⟨259, true, (440901/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [13, 94, 99, 95, 76], ⟨138, true, (61203/500000)⟩⟩, ⟨.polynomial 6, [109, 58, 102, 21, 80], ⟨129, true, (51917/500000)⟩⟩, ⟨.polynomial 7, [47, 87, 103, 95, 80], ⟨139, true, (13387/100000)⟩⟩, ⟨.polynomial 81, [44, 86, 56, 89, 35], ⟨479, true, (4891/40000)⟩⟩, ⟨.polynomial 9, [23, 89, 2, 91, 72], ⟨149, true, (20219/200000)⟩⟩, ⟨.polynomial 65, [53, 30, 94, 29, 25, 107, 75], ⟨47, true, (23503/125000)⟩⟩, ⟨.polynomial 76, [99, 106, 10, 110, 97, 21, 83], ⟨356, true, (169311/1000000)⟩⟩, ⟨.polynomial 14, [98, 15, 40, 16, 6, 104, 82], ⟨168, true, (15261/125000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (15261/125000)⟩, ⟨356, true, (169311/1000000)⟩, ⟨47, true, (23503/125000)⟩, ⟨149, true, (20219/200000)⟩, ⟨479, true, (4891/40000)⟩, ⟨139, true, (13387/100000)⟩, ⟨129, true, (51917/500000)⟩, ⟨138, true, (61203/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [28, 41, 13, 45, 54, 99, 75], ⟨346, true, (78553/500000)⟩⟩, ⟨.polynomial 20, [115, 95, 111, 104, 27, 98, 88], ⟨357, true, (18261/100000)⟩⟩, ⟨.polynomial 21, [112, 15, 24, 99, 25, 96, 89], ⟨578, true, (20023/125000)⟩⟩, ⟨.polynomial 67, [51, 6, 46, 31, 11, 97, 22], ⟨279, true, (167489/1000000)⟩⟩, ⟨.polynomial 68, [121, 15, 61, 109, 14, 67, 83], ⟨56, true, (181731/1000000)⟩⟩, ⟨.polynomial 23, [122, 63, 33, 115, 121, 43, 92], ⟨257, true, (1153/8000)⟩⟩, ⟨.polynomial 69, [62, 97, 101, 36, 21, 100, 85], ⟨157, true, (55749/500000)⟩⟩, ⟨.polynomial 26, [121, 98, 31, 105, 60, 38, 80], ⟨79, true, (79131/500000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (79131/500000)⟩, ⟨157, true, (55749/500000)⟩, ⟨257, true, (1153/8000)⟩, ⟨56, true, (181731/1000000)⟩, ⟨279, true, (167489/1000000)⟩, ⟨578, true, (20023/125000)⟩, ⟨357, true, (18261/100000)⟩, ⟨346, true, (78553/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨79, true, (79131/500000)⟩, ⟨157, true, (55749/500000)⟩, ⟨257, true, (1153/8000)⟩, ⟨56, true, (181731/1000000)⟩, ⟨279, true, (167489/1000000)⟩, ⟨578, true, (20023/125000)⟩, ⟨357, true, (18261/100000)⟩, ⟨346, true, (78553/500000)⟩, ⟨168, true, (15261/125000)⟩, ⟨356, true, (169311/1000000)⟩, ⟨47, true, (23503/125000)⟩, ⟨149, true, (20219/200000)⟩, ⟨479, true, (4891/40000)⟩, ⟨139, true, (13387/100000)⟩, ⟨129, true, (51917/500000)⟩, ⟨138, true, (61203/500000)⟩, ⟨126, true, (17489/100000)⟩, ⟨569, true, (33679/100000)⟩, ⟨148, true, (360467/1000000)⟩, ⟨146, true, (384419/1000000)⟩, ⟨258, true, (371913/1000000)⟩, ⟨247, false, (112077/200000)⟩, ⟨237, true, (337213/1000000)⟩, ⟨78, true, (358611/1000000)⟩, ⟨48, true, (88321/250000)⟩, ⟨249, true, (44669/62500)⟩, ⟨124, true, (739659/1000000)⟩, ⟨367, true, (10213/100000)⟩, ⟨127, true, (22311/100000)⟩, ⟨579, true, (1627/12500)⟩, ⟨27, true, (33047/250000)⟩, ⟨17, true, (5583/31250)⟩, ⟨457, true, (18719/200000)⟩, ⟨378, true, (105447/1000000)⟩, ⟨16, true, (18273/100000)⟩, ⟨679, true, (20681/200000)⟩, ⟨236, true, (65317/500000)⟩, ⟨467, true, (163059/1000000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨24, false, (6123408035821/10040000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 26, 28, 30, 33, 35, 36, 37, 38, 39, 40, 41, 46, 47, 50, 51, 53, 55, 64, 71, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 28, [10, 31, 63], ⟨14, true, (2873/6250)⟩⟩, ⟨.polynomial 82, [11, 1, 13], ⟨49, true, (468561/1000000)⟩⟩, ⟨.polynomial 70, [81, 33, 3], ⟨15, true, (191577/500000)⟩⟩, ⟨.polynomial 31, [39, 19, 71], ⟨123, true, (99631/250000)⟩⟩, ⟨.polynomial 78, [53, 79, 20], ⟨146, false, (121721/200000)⟩⟩, ⟨.polynomial 38, [42, 17, 40], ⟨469, true, (388739/1000000)⟩⟩, ⟨.polynomial 39, [7, 11, 67], ⟨158, true, (182341/500000)⟩⟩, ⟨.polynomial 40, [31, 66], ⟨248, true, (7133/50000)⟩⟩]
def state61 : List Endpoint := [⟨248, true, (7133/50000)⟩, ⟨158, true, (182341/500000)⟩, ⟨469, true, (388739/1000000)⟩, ⟨146, false, (121721/200000)⟩, ⟨123, true, (99631/250000)⟩, ⟨15, true, (191577/500000)⟩, ⟨49, true, (468561/1000000)⟩, ⟨14, true, (2873/6250)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [30, 29], ⟨234, true, (38123/250000)⟩⟩, ⟨.polynomial 73, [6], ⟨13, true, (191577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 17, 90, 92, 89, 16, 42], ⟨567, true, (20647/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 79, 45, 93, 35, 82, 29], ⟨468, true, (83683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 80, 46, 94, 35, 45, 73], ⟨678, true, (133873/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 14, 44, 92, 99, 51, 39], ⟨247, true, (3731/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 15, 45, 93, 98, 88, 30], ⟨267, true, (104539/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 16, 46, 94, 95, 54, 34], ⟨467, true, (40813/250000)⟩⟩]
def state62 : List Endpoint := [⟨467, true, (40813/250000)⟩, ⟨267, true, (104539/1000000)⟩, ⟨247, true, (3731/10000)⟩, ⟨678, true, (133873/1000000)⟩, ⟨468, true, (83683/500000)⟩, ⟨567, true, (20647/200000)⟩, ⟨13, true, (191577/500000)⟩, ⟨234, true, (38123/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [71, 17, 47, 95, 40, 81, 34], ⟨478, true, (174661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 25, 94, 51, 104, 13, 93], ⟨236, true, (65367/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [69, 86, 34, 0, 38, 87, 11], ⟨568, true, (93059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 87, 35, 1, 23, 86, 79], ⟨679, true, (12937/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [60, 47, 5, 2, 34, 33, 80], ⟨169, true, (102117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 60, 95, 96, 106, 20, 18], ⟨16, true, (91497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 41, 38, 97, 98, 93, 37], ⟨368, true, (2403/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [72, 86, 51, 9, 72], ⟨127, false, (82079/200000)⟩⟩]
def state63 : List Endpoint := [⟨127, false, (82079/200000)⟩, ⟨368, true, (2403/25000)⟩, ⟨16, true, (91497/500000)⟩, ⟨169, true, (102117/1000000)⟩, ⟨679, true, (12937/125000)⟩, ⟨568, true, (93059/500000)⟩, ⟨236, true, (65367/500000)⟩, ⟨478, true, (174661/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [73, 87, 52, 10, 15, 96], ⟨347, true, (43299/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 88, 53, 11, 101, 96, 40], ⟨378, true, (105517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [75, 89, 54, 12, 64, 92], ⟨457, true, (93617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [48, 11, 12, 102, 53, 55], ⟨126, true, (175009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 12, 13, 103, 53, 32], ⟨269, true, (161123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [77, 23, 0, 104, 77], ⟨469, false, (155593/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [76, 11, 103, 104, 60, 109, 53], ⟨67, true, (32983/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 43, 98, 6, 99, 50, 10], ⟨167, true, (2007/15625)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (2007/15625)⟩, ⟨67, true, (32983/250000)⟩, ⟨469, false, (155593/250000)⟩, ⟨269, true, (161123/1000000)⟩, ⟨126, true, (175009/1000000)⟩, ⟨457, true, (93617/1000000)⟩, ⟨378, true, (105517/1000000)⟩, ⟨347, true, (43299/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨167, true, (2007/15625)⟩, ⟨67, true, (32983/250000)⟩, ⟨469, false, (155593/250000)⟩, ⟨126, true, (175009/1000000)⟩, ⟨457, true, (93617/1000000)⟩, ⟨378, true, (105517/1000000)⟩, ⟨127, false, (82079/200000)⟩, ⟨368, true, (2403/25000)⟩, ⟨16, true, (91497/500000)⟩, ⟨679, true, (12937/125000)⟩, ⟨568, true, (93059/500000)⟩, ⟨236, true, (65367/500000)⟩, ⟨478, true, (174661/1000000)⟩, ⟨467, true, (40813/250000)⟩, ⟨267, true, (104539/1000000)⟩, ⟨247, true, (3731/10000)⟩, ⟨678, true, (133873/1000000)⟩, ⟨468, true, (83683/500000)⟩, ⟨567, true, (20647/200000)⟩, ⟨13, true, (191577/500000)⟩, ⟨248, true, (7133/50000)⟩, ⟨146, false, (121721/200000)⟩, ⟨15, true, (191577/500000)⟩, ⟨49, true, (468561/1000000)⟩, ⟨157, true, (55749/500000)⟩, ⟨257, true, (1153/8000)⟩, ⟨56, true, (181731/1000000)⟩, ⟨279, true, (167489/1000000)⟩, ⟨578, true, (20023/125000)⟩, ⟨357, true, (18261/100000)⟩, ⟨356, true, (169311/1000000)⟩, ⟨149, true, (20219/200000)⟩, ⟨479, true, (4891/40000)⟩, ⟨129, true, (51917/500000)⟩, ⟨569, true, (33679/100000)⟩, ⟨124, true, (739659/1000000)⟩, ⟨579, true, (1627/12500)⟩, ⟨245, true, (386827/1000000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨128, false, (52705717503/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 30, 33, 34, 35, 36, 37, 38, 41, 43, 44, 46, 49, 58, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 36, 65, 29, 19, 22, 76], ⟨17, true, (178991/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 1, 14, 62, 85, 84, 83], ⟨27, true, (26451/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 2, 15, 63, 64, 62, 36], ⟨579, true, (130253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 12, 35, 16, 38, 6, 36], ⟨127, true, (4471/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 63, 32, 28, 34, 70, 11], ⟨367, true, (102161/1000000)⟩⟩, ⟨.polynomial 42, [19, 5], ⟨124, true, (739837/1000000)⟩⟩, ⟨.polynomial 43, [20, 15], ⟨249, true, (142977/200000)⟩⟩, ⟨.polynomial 45, [87, 8, 2], ⟨37, true, (327093/1000000)⟩⟩]
def state65 : List Endpoint := [⟨37, true, (327093/1000000)⟩, ⟨249, true, (142977/200000)⟩, ⟨124, true, (739837/1000000)⟩, ⟨367, true, (102161/1000000)⟩, ⟨127, true, (4471/20000)⟩, ⟨579, true, (130253/1000000)⟩, ⟨27, true, (26451/200000)⟩, ⟨17, true, (178991/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 46, [86, 83, 25], ⟨48, true, (176683/500000)⟩⟩, ⟨.polynomial 49, [35, 84, 19], ⟨58, true, (460849/1000000)⟩⟩, ⟨.polynomial 50, [11, 85, 26], ⟨78, true, (71761/200000)⟩⟩, ⟨.polynomial 52, [22, 14, 77], ⟨123, true, (398743/1000000)⟩⟩, ⟨.polynomial 53, [23, 26, 7], ⟨237, true, (168717/500000)⟩⟩, ⟨.polynomial 79, [61, 86, 16], ⟨146, false, (304243/500000)⟩⟩, ⟨.polynomial 54, [62, 10, 75], ⟨247, false, (111989/200000)⟩⟩, ⟨.polynomial 55, [40, 11, 39], ⟨125, true, (479173/1000000)⟩⟩]
def state66 : List Endpoint := [⟨125, true, (479173/1000000)⟩, ⟨247, false, (111989/200000)⟩, ⟨146, false, (304243/500000)⟩, ⟨237, true, (168717/500000)⟩, ⟨123, true, (398743/1000000)⟩, ⟨78, true, (71761/200000)⟩, ⟨58, true, (460849/1000000)⟩, ⟨48, true, (176683/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [88, 87, 26], ⟨258, true, (186059/500000)⟩⟩, ⟨.polynomial 57, [42, 44, 14], ⟨259, true, (441867/1000000)⟩⟩, ⟨.polynomial 74, [79, 31, 18], ⟨146, true, (3847/10000)⟩⟩, ⟨.polynomial 58, [80, 31, 78], ⟨148, true, (360661/1000000)⟩⟩, ⟨.polynomial 75, [44, 38, 20], ⟨156, true, (343181/1000000)⟩⟩, ⟨.polynomial 59, [39, 18, 30], ⟨569, true, (42123/125000)⟩⟩, ⟨.polynomial 60, [106, 55, 105, 15, 70], ⟨29, true, (13613/125000)⟩⟩, ⟨.polynomial 62, [17, 37, 96, 19, 8], ⟨126, true, (43813/250000)⟩⟩]
def state67 : List Endpoint := [⟨126, true, (43813/250000)⟩, ⟨29, true, (13613/125000)⟩, ⟨569, true, (42123/125000)⟩, ⟨156, true, (343181/1000000)⟩, ⟨148, true, (360661/1000000)⟩, ⟨146, true, (3847/10000)⟩, ⟨259, true, (441867/1000000)⟩, ⟨258, true, (186059/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [97, 51, 17, 38, 9], ⟨269, true, (161283/1000000)⟩⟩, ⟨.polynomial 63, [13, 94, 99, 95, 77], ⟨138, true, (61249/500000)⟩⟩, ⟨.polynomial 6, [109, 57, 102, 20, 81], ⟨129, true, (103861/1000000)⟩⟩, ⟨.polynomial 7, [46, 87, 103, 95, 81], ⟨139, true, (133999/1000000)⟩⟩, ⟨.polynomial 81, [43, 86, 55, 89, 34], ⟨479, true, (122503/1000000)⟩⟩, ⟨.polynomial 9, [22, 89, 2, 91, 73], ⟨149, true, (101121/1000000)⟩⟩, ⟨.polynomial 65, [67, 29, 94, 28, 24, 107, 76], ⟨47, true, (188213/1000000)⟩⟩, ⟨.polynomial 76, [99, 106, 10, 110, 97, 21, 84], ⟨356, true, (169431/1000000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (169431/1000000)⟩, ⟨47, true, (188213/1000000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨479, true, (122503/1000000)⟩, ⟨139, true, (133999/1000000)⟩, ⟨129, true, (103861/1000000)⟩, ⟨138, true, (61249/500000)⟩, ⟨269, true, (161283/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 14, [98, 15, 39, 16, 6, 104, 83], ⟨168, true, (7641/62500)⟩⟩, ⟨.polynomial 66, [27, 40, 13, 44, 53, 99, 76], ⟨346, true, (157223/1000000)⟩⟩, ⟨.polynomial 20, [115, 95, 111, 104, 26, 98, 89], ⟨357, true, (18263/100000)⟩⟩, ⟨.polynomial 21, [112, 15, 24, 99, 25, 96, 90], ⟨578, true, (80157/500000)⟩⟩, ⟨.polynomial 67, [50, 6, 45, 30, 11, 97, 22], ⟨279, true, (8393/50000)⟩⟩, ⟨.polynomial 68, [121, 15, 60, 109, 14, 75, 84], ⟨56, true, (36387/200000)⟩⟩, ⟨.polynomial 23, [122, 62, 32, 115, 121, 42, 93], ⟨257, true, (577/4000)⟩⟩, ⟨.polynomial 69, [76, 97, 101, 35, 21, 100, 86], ⟨157, true, (111647/1000000)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (111647/1000000)⟩, ⟨257, true, (577/4000)⟩, ⟨56, true, (36387/200000)⟩, ⟨279, true, (8393/50000)⟩, ⟨578, true, (80157/500000)⟩, ⟨357, true, (18263/100000)⟩, ⟨346, true, (157223/1000000)⟩, ⟨168, true, (7641/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨157, true, (111647/1000000)⟩, ⟨257, true, (577/4000)⟩, ⟨56, true, (36387/200000)⟩, ⟨279, true, (8393/50000)⟩, ⟨578, true, (80157/500000)⟩, ⟨357, true, (18263/100000)⟩, ⟨346, true, (157223/1000000)⟩, ⟨168, true, (7641/62500)⟩, ⟨356, true, (169431/1000000)⟩, ⟨47, true, (188213/1000000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨479, true, (122503/1000000)⟩, ⟨139, true, (133999/1000000)⟩, ⟨129, true, (103861/1000000)⟩, ⟨138, true, (61249/500000)⟩, ⟨126, true, (43813/250000)⟩, ⟨569, true, (42123/125000)⟩, ⟨148, true, (360661/1000000)⟩, ⟨146, true, (3847/10000)⟩, ⟨258, true, (186059/500000)⟩, ⟨247, false, (111989/200000)⟩, ⟨237, true, (168717/500000)⟩, ⟨78, true, (71761/200000)⟩, ⟨48, true, (176683/500000)⟩, ⟨249, true, (142977/200000)⟩, ⟨124, true, (739837/1000000)⟩, ⟨367, true, (102161/1000000)⟩, ⟨127, true, (4471/20000)⟩, ⟨579, true, (130253/1000000)⟩, ⟨27, true, (26451/200000)⟩, ⟨17, true, (178991/1000000)⟩, ⟨457, true, (93617/1000000)⟩, ⟨378, true, (105517/1000000)⟩, ⟨16, true, (91497/500000)⟩, ⟨679, true, (12937/125000)⟩, ⟨236, true, (65367/500000)⟩, ⟨467, true, (40813/250000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51775343333/63001000000)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (51637806377/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 23, 25, 27, 29, 31, 33, 34, 35, 36, 37, 38, 39, 44, 45, 48, 49, 51, 53, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 28, [9, 30, 60], ⟨14, true, (115051/250000)⟩⟩, ⟨.polynomial 70, [77, 31, 1], ⟨15, true, (191819/500000)⟩⟩, ⟨.polynomial 31, [37, 17, 67], ⟨123, true, (199493/500000)⟩⟩, ⟨.polynomial 78, [50, 75, 18], ⟨146, false, (608243/1000000)⟩⟩, ⟨.polynomial 38, [40, 15, 38], ⟨469, true, (389251/1000000)⟩⟩, ⟨.polynomial 39, [5, 9, 63], ⟨158, true, (364961/1000000)⟩⟩, ⟨.polynomial 72, [27, 26], ⟨234, true, (152737/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨13, true, (191819/500000)⟩⟩]
def state70 : List Endpoint := [⟨13, true, (191819/500000)⟩, ⟨234, true, (152737/1000000)⟩, ⟨158, true, (364961/1000000)⟩, ⟨469, true, (389251/1000000)⟩, ⟨146, false, (608243/1000000)⟩, ⟨123, true, (199493/500000)⟩, ⟨15, true, (191819/500000)⟩, ⟨14, true, (115051/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 14, 85, 86, 84, 13, 39], ⟨567, true, (103239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 74, 42, 87, 32, 77, 26], ⟨468, true, (41851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 75, 43, 88, 32, 42, 68], ⟨678, true, (5357/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 11, 41, 87, 93, 48, 36], ⟨247, true, (18659/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 12, 42, 88, 92, 83, 27], ⟨267, true, (10459/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 13, 43, 89, 90, 51, 31], ⟨467, true, (81673/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 14, 44, 90, 37, 76, 31], ⟨478, true, (174761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 22, 89, 48, 98, 12, 88], ⟨236, true, (130791/1000000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (130791/1000000)⟩, ⟨478, true, (174761/1000000)⟩, ⟨467, true, (81673/500000)⟩, ⟨267, true, (10459/100000)⟩, ⟨247, true, (18659/50000)⟩, ⟨678, true, (5357/40000)⟩, ⟨468, true, (41851/250000)⟩, ⟨567, true, (103239/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [65, 81, 31, 0, 35, 82, 10], ⟨568, true, (7449/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 82, 32, 1, 20, 81, 74], ⟨679, true, (25887/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [57, 44, 5, 2, 31, 30, 75], ⟨169, true, (102149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 57, 90, 91, 100, 18, 17], ⟨16, true, (45783/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 38, 35, 92, 93, 88, 34], ⟨368, true, (96129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 81, 48, 9, 68], ⟨127, false, (82063/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 82, 49, 10, 15, 91], ⟨347, true, (54141/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [43, 9, 10, 95, 48, 50], ⟨126, true, (4383/25000)⟩⟩]
def state72 : List Endpoint := [⟨126, true, (4383/25000)⟩, ⟨347, true, (54141/250000)⟩, ⟨127, false, (82063/200000)⟩, ⟨368, true, (96129/1000000)⟩, ⟨16, true, (45783/250000)⟩, ⟨169, true, (102149/1000000)⟩, ⟨679, true, (25887/250000)⟩, ⟨568, true, (7449/40000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [44, 10, 11, 96, 48, 27], ⟨269, true, (16141/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [71, 20, 0, 97, 71], ⟨469, false, (124417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [72, 37, 29, 14, 63, 87], ⟨457, true, (4683/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [71, 10, 97, 98, 56, 103, 49], ⟨67, true, (65987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 39, 92, 5, 93, 46, 9], ⟨167, true, (128489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 57, 93, 34, 21, 27, 104], ⟨17, true, (179171/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 1, 16, 90, 112, 111, 110], ⟨27, true, (132291/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 2, 17, 91, 92, 90, 47], ⟨579, true, (26061/200000)⟩⟩]
def state73 : List Endpoint := [⟨579, true, (26061/200000)⟩, ⟨27, true, (132291/1000000)⟩, ⟨17, true, (179171/1000000)⟩, ⟨167, true, (128489/1000000)⟩, ⟨67, true, (65987/500000)⟩, ⟨457, true, (4683/50000)⟩, ⟨469, false, (124417/200000)⟩, ⟨269, true, (16141/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨579, true, (26061/200000)⟩, ⟨27, true, (132291/1000000)⟩, ⟨17, true, (179171/1000000)⟩, ⟨167, true, (128489/1000000)⟩, ⟨67, true, (65987/500000)⟩, ⟨457, true, (4683/50000)⟩, ⟨469, false, (124417/200000)⟩, ⟨126, true, (4383/25000)⟩, ⟨127, false, (82063/200000)⟩, ⟨368, true, (96129/1000000)⟩, ⟨16, true, (45783/250000)⟩, ⟨679, true, (25887/250000)⟩, ⟨568, true, (7449/40000)⟩, ⟨236, true, (130791/1000000)⟩, ⟨478, true, (174761/1000000)⟩, ⟨467, true, (81673/500000)⟩, ⟨267, true, (10459/100000)⟩, ⟨247, true, (18659/50000)⟩, ⟨678, true, (5357/40000)⟩, ⟨468, true, (41851/250000)⟩, ⟨567, true, (103239/1000000)⟩, ⟨13, true, (191819/500000)⟩, ⟨157, true, (111647/1000000)⟩, ⟨257, true, (577/4000)⟩, ⟨56, true, (36387/200000)⟩, ⟨279, true, (8393/50000)⟩, ⟨578, true, (80157/500000)⟩, ⟨356, true, (169431/1000000)⟩, ⟨149, true, (101121/1000000)⟩, ⟨479, true, (122503/1000000)⟩, ⟨129, true, (103861/1000000)⟩, ⟨124, true, (739837/1000000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (25598486911/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (28503373/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (143430101611/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 35, 36, 40, 42, 43, 45, 57, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 11, 29, 15, 31, 7, 30], ⟨127, true, (223793/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 52, 27, 23, 28, 59, 10], ⟨367, true, (3193/31250)⟩⟩, ⟨.polynomial 42, [18, 5], ⟨124, true, (739929/1000000)⟩⟩, ⟨.polynomial 43, [19, 14], ⟨249, true, (178747/250000)⟩⟩, ⟨.polynomial 45, [75, 8, 2], ⟨37, true, (6543/20000)⟩⟩, ⟨.polynomial 46, [75, 72, 24], ⟨48, true, (88351/250000)⟩⟩, ⟨.polynomial 49, [30, 73, 18], ⟨58, true, (11529/25000)⟩⟩, ⟨.polynomial 50, [11, 74, 25], ⟨78, true, (358899/1000000)⟩⟩]
def state74 : List Endpoint := [⟨78, true, (358899/1000000)⟩, ⟨58, true, (11529/25000)⟩, ⟨48, true, (88351/250000)⟩, ⟨37, true, (6543/20000)⟩, ⟨249, true, (178747/250000)⟩, ⟨124, true, (739929/1000000)⟩, ⟨367, true, (3193/31250)⟩, ⟨127, true, (223793/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 52, [21, 15, 66], ⟨123, true, (399111/1000000)⟩⟩, ⟨.polynomial 53, [22, 25, 7], ⟨237, true, (337557/1000000)⟩⟩, ⟨.polynomial 79, [51, 75, 17], ⟨146, false, (24327/40000)⟩⟩, ⟨.polynomial 54, [52, 10, 64], ⟨247, false, (279851/500000)⟩⟩, ⟨.polynomial 55, [35, 11, 34], ⟨125, true, (47969/100000)⟩⟩, ⟨.polynomial 56, [77, 76, 25], ⟨258, true, (14889/40000)⟩⟩, ⟨.polynomial 57, [37, 39, 14], ⟨259, true, (88483/200000)⟩⟩, ⟨.polynomial 74, [68, 30, 18], ⟨146, true, (76967/200000)⟩⟩]
def state75 : List Endpoint := [⟨146, true, (76967/200000)⟩, ⟨259, true, (88483/200000)⟩, ⟨258, true, (14889/40000)⟩, ⟨125, true, (47969/100000)⟩, ⟨247, false, (279851/500000)⟩, ⟨146, false, (24327/40000)⟩, ⟨237, true, (337557/1000000)⟩, ⟨123, true, (399111/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 58, [69, 30, 67], ⟨148, true, (360761/1000000)⟩⟩, ⟨.polynomial 59, [37, 17, 28], ⟨569, true, (84273/250000)⟩⟩, ⟨.polynomial 62, [15, 34, 83, 17, 6], ⟨126, true, (175453/1000000)⟩⟩, ⟨.polynomial 80, [84, 44, 15, 35, 7], ⟨269, true, (161499/1000000)⟩⟩, ⟨.polynomial 63, [11, 81, 86, 82, 65], ⟨138, true, (2451/20000)⟩⟩, ⟨.polynomial 6, [95, 49, 89, 18, 69], ⟨129, true, (25969/250000)⟩⟩, ⟨.polynomial 7, [43, 74, 90, 82, 69], ⟨139, true, (134067/1000000)⟩⟩, ⟨.polynomial 81, [40, 73, 48, 76, 31], ⟨479, true, (122629/1000000)⟩⟩]
def state76 : List Endpoint := [⟨479, true, (122629/1000000)⟩, ⟨139, true, (134067/1000000)⟩, ⟨129, true, (25969/250000)⟩, ⟨138, true, (2451/20000)⟩, ⟨269, true, (161499/1000000)⟩, ⟨126, true, (175453/1000000)⟩, ⟨569, true, (84273/250000)⟩, ⟨148, true, (360761/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 9, [20, 76, 2, 78, 62], ⟨149, true, (6321/62500)⟩⟩, ⟨.polynomial 65, [57, 27, 81, 26, 22, 94, 64], ⟨47, true, (188313/1000000)⟩⟩, ⟨.polynomial 14, [84, 12, 35, 13, 5, 90, 70], ⟨168, true, (122347/1000000)⟩⟩, ⟨.polynomial 20, [99, 80, 96, 89, 22, 83, 75], ⟨357, true, (182639/1000000)⟩⟩, ⟨.polynomial 21, [97, 11, 20, 84, 21, 81, 76], ⟨578, true, (8019/50000)⟩⟩, ⟨.polynomial 67, [45, 4, 40, 26, 9, 82, 18], ⟨279, true, (168069/1000000)⟩⟩, ⟨.polynomial 23, [105, 52, 27, 99, 104, 35, 78], ⟨257, true, (72161/500000)⟩⟩, ⟨.polynomial 69, [63, 81, 85, 30, 16, 84, 71], ⟨157, true, (111731/1000000)⟩⟩]
def state77 : List Endpoint := [⟨157, true, (111731/1000000)⟩, ⟨257, true, (72161/500000)⟩, ⟨279, true, (168069/1000000)⟩, ⟨578, true, (8019/50000)⟩, ⟨357, true, (182639/1000000)⟩, ⟨168, true, (122347/1000000)⟩, ⟨47, true, (188313/1000000)⟩, ⟨149, true, (6321/62500)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨157, true, (111731/1000000)⟩, ⟨257, true, (72161/500000)⟩, ⟨279, true, (168069/1000000)⟩, ⟨578, true, (8019/50000)⟩, ⟨357, true, (182639/1000000)⟩, ⟨168, true, (122347/1000000)⟩, ⟨47, true, (188313/1000000)⟩, ⟨149, true, (6321/62500)⟩, ⟨479, true, (122629/1000000)⟩, ⟨139, true, (134067/1000000)⟩, ⟨129, true, (25969/250000)⟩, ⟨138, true, (2451/20000)⟩, ⟨126, true, (175453/1000000)⟩, ⟨569, true, (84273/250000)⟩, ⟨148, true, (360761/1000000)⟩, ⟨146, true, (76967/200000)⟩, ⟨258, true, (14889/40000)⟩, ⟨247, false, (279851/500000)⟩, ⟨237, true, (337557/1000000)⟩, ⟨48, true, (88351/250000)⟩, ⟨249, true, (178747/250000)⟩, ⟨124, true, (739929/1000000)⟩, ⟨367, true, (3193/31250)⟩, ⟨127, true, (223793/1000000)⟩, ⟨579, true, (26061/200000)⟩, ⟨17, true, (179171/1000000)⟩, ⟨16, true, (45783/250000)⟩, ⟨679, true, (25887/250000)⟩, ⟨236, true, (130791/1000000)⟩, ⟨467, true, (81673/500000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨456, true, (200827/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (170370609039391/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 26, 28, 29, 30, 31, 32, 34, 42, 43, 45, 47, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 28, [6, 25, 50], ⟨14, true, (115121/250000)⟩⟩, ⟨.polynomial 70, [66, 26, 1], ⟨15, true, (191951/500000)⟩⟩, ⟨.polynomial 31, [30, 14, 57], ⟨123, true, (99811/250000)⟩⟩, ⟨.polynomial 78, [41, 64, 15], ⟨146, false, (304021/500000)⟩⟩, ⟨.polynomial 38, [33, 12, 31], ⟨469, true, (389523/1000000)⟩⟩, ⟨.polynomial 39, [5, 8, 53], ⟨158, true, (365111/1000000)⟩⟩, ⟨.polynomial 72, [24, 23], ⟨234, true, (152873/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨13, true, (191951/500000)⟩⟩]
def state78 : List Endpoint := [⟨13, true, (191951/500000)⟩, ⟨234, true, (152873/1000000)⟩, ⟨158, true, (365111/1000000)⟩, ⟨469, true, (389523/1000000)⟩, ⟨146, false, (304021/500000)⟩, ⟨123, true, (99811/250000)⟩, ⟨15, true, (191951/500000)⟩, ⟨14, true, (115121/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 63, 34, 75, 27, 65, 22], ⟨468, true, (2616/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 9, 34, 74, 79, 39, 30], ⟨247, true, (186611/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 10, 35, 75, 78, 70, 22], ⟨267, true, (52309/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 11, 36, 76, 77, 42, 26], ⟨467, true, (32679/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 12, 37, 77, 31, 64, 26], ⟨478, true, (87407/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 18, 76, 39, 84, 10, 75], ⟨236, true, (130823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 69, 26, 0, 30, 70, 8], ⟨568, true, (186283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 70, 27, 1, 17, 69, 62], ⟨679, true, (51789/500000)⟩⟩]
def state79 : List Endpoint := [⟨679, true, (51789/500000)⟩, ⟨568, true, (186283/1000000)⟩, ⟨236, true, (130823/1000000)⟩, ⟨478, true, (87407/500000)⟩, ⟨467, true, (32679/200000)⟩, ⟨267, true, (52309/500000)⟩, ⟨247, true, (186611/500000)⟩, ⟨468, true, (2616/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [48, 38, 5, 2, 26, 25, 63], ⟨169, true, (51083/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 48, 77, 78, 86, 16, 15], ⟨16, true, (183207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 33, 30, 79, 80, 75, 29], ⟨368, true, (19227/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 69, 42, 9, 12, 77], ⟨347, true, (216601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [37, 8, 9, 81, 41, 43], ⟨126, true, (17549/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 9, 10, 82, 41, 23], ⟨269, true, (161569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [59, 17, 0, 83, 59], ⟨469, false, (310963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [60, 31, 25, 13, 53, 74], ⟨457, true, (2343/25000)⟩⟩]
def state80 : List Endpoint := [⟨457, true, (2343/25000)⟩, ⟨469, false, (310963/500000)⟩, ⟨269, true, (161569/1000000)⟩, ⟨126, true, (17549/100000)⟩, ⟨347, true, (216601/1000000)⟩, ⟨368, true, (19227/200000)⟩, ⟨16, true, (183207/1000000)⟩, ⟨169, true, (51083/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨457, true, (2343/25000)⟩, ⟨469, false, (310963/500000)⟩, ⟨126, true, (17549/100000)⟩, ⟨347, true, (216601/1000000)⟩, ⟨368, true, (19227/200000)⟩, ⟨16, true, (183207/1000000)⟩, ⟨169, true, (51083/500000)⟩, ⟨679, true, (51789/500000)⟩, ⟨568, true, (186283/1000000)⟩, ⟨236, true, (130823/1000000)⟩, ⟨478, true, (87407/500000)⟩, ⟨467, true, (32679/200000)⟩, ⟨267, true, (52309/500000)⟩, ⟨468, true, (2616/15625)⟩, ⟨13, true, (191951/500000)⟩, ⟨146, false, (304021/500000)⟩, ⟨15, true, (191951/500000)⟩, ⟨157, true, (111731/1000000)⟩, ⟨257, true, (72161/500000)⟩, ⟨279, true, (168069/1000000)⟩, ⟨357, true, (182639/1000000)⟩, ⟨149, true, (6321/62500)⟩, ⟨479, true, (122629/1000000)⟩, ⟨129, true, (25969/250000)⟩, ⟨569, true, (84273/250000)⟩, ⟨146, true, (76967/200000)⟩, ⟨124, true, (739929/1000000)⟩, ⟨579, true, (26061/200000)⟩, ⟨245, true, (386827/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2067008697/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2067008697/2520040000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59058409/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 22, 24, 25, 26, 28, 31, 32, 34, 37, 39, 45, 48, 54, 57, 58, 59, 60, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [30, 22, 45, 3, 46, 25, 6], ⟨167, true, (128509/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 28, 46, 21, 15, 17, 55], ⟨17, true, (179269/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [17, 1, 13, 44, 61, 60, 59], ⟨27, true, (13231/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 2, 14, 45, 46, 44, 27], ⟨579, true, (130333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 11, 26, 15, 30, 6, 27], ⟨127, true, (223927/1000000)⟩⟩, ⟨.polynomial 42, [17, 4], ⟨124, true, (739977/1000000)⟩⟩, ⟨.polynomial 43, [18, 13], ⟨249, true, (357523/500000)⟩⟩, ⟨.polynomial 46, [63, 60, 20], ⟨48, true, (22089/62500)⟩⟩]
def state81 : List Endpoint := [⟨48, true, (22089/62500)⟩, ⟨249, true, (357523/500000)⟩, ⟨124, true, (739977/1000000)⟩, ⟨127, true, (223927/1000000)⟩, ⟨579, true, (130333/1000000)⟩, ⟨27, true, (13231/100000)⟩, ⟨17, true, (179269/1000000)⟩, ⟨167, true, (128509/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 52, [17, 10, 54], ⟨123, true, (399313/1000000)⟩⟩, ⟨.polynomial 79, [42, 60, 11], ⟨146, false, (121601/200000)⟩⟩, ⟨.polynomial 54, [43, 5, 52], ⟨247, false, (34973/62500)⟩⟩, ⟨.polynomial 55, [29, 6, 28], ⟨125, true, (23999/50000)⟩⟩, ⟨.polynomial 56, [62, 61, 20], ⟨258, true, (372283/1000000)⟩⟩, ⟨.polynomial 58, [55, 23, 53], ⟨148, true, (180407/500000)⟩⟩, ⟨.polynomial 62, [8, 26, 65, 9, 3], ⟨126, true, (43891/250000)⟩⟩, ⟨.polynomial 80, [66, 34, 8, 27, 4], ⟨269, true, (161619/1000000)⟩⟩]
def state82 : List Endpoint := [⟨269, true, (161619/1000000)⟩, ⟨126, true, (43891/250000)⟩, ⟨148, true, (180407/500000)⟩, ⟨258, true, (372283/1000000)⟩, ⟨125, true, (23999/50000)⟩, ⟨247, false, (34973/62500)⟩, ⟨146, false, (121601/200000)⟩, ⟨123, true, (399313/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 63, [7, 63, 68, 64, 52], ⟨138, true, (61289/500000)⟩⟩, ⟨.polynomial 6, [75, 38, 71, 11, 55], ⟨129, true, (25971/250000)⟩⟩, ⟨.polynomial 9, [11, 59, 0, 61, 49], ⟨149, true, (12643/125000)⟩⟩, ⟨.polynomial 65, [47, 17, 63, 16, 13, 74, 51], ⟨47, true, (11773/62500)⟩⟩, ⟨.polynomial 14, [66, 7, 24, 8, 3, 70, 55], ⟨168, true, (61199/500000)⟩⟩, ⟨.polynomial 67, [33, 2, 28, 15, 5, 63, 11], ⟨279, true, (33637/200000)⟩⟩, ⟨.polynomial 23, [81, 39, 16, 77, 80, 22, 60], ⟨257, true, (144367/1000000)⟩⟩, ⟨.polynomial 28, [3, 21, 65], ⟨14, true, (460637/1000000)⟩⟩]
def state83 : List Endpoint := [⟨14, true, (460637/1000000)⟩, ⟨257, true, (144367/1000000)⟩, ⟨279, true, (33637/200000)⟩, ⟨168, true, (61199/500000)⟩, ⟨47, true, (11773/62500)⟩, ⟨149, true, (12643/125000)⟩, ⟨129, true, (25971/250000)⟩, ⟨138, true, (61289/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨14, true, (460637/1000000)⟩, ⟨257, true, (144367/1000000)⟩, ⟨279, true, (33637/200000)⟩, ⟨168, true, (61199/500000)⟩, ⟨126, true, (43891/250000)⟩, ⟨148, true, (180407/500000)⟩, ⟨48, true, (22089/62500)⟩, ⟨124, true, (739977/1000000)⟩, ⟨579, true, (130333/1000000)⟩, ⟨16, true, (183207/1000000)⟩, ⟨236, true, (130823/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 9, 10, 16, 18, 20, 29, 33, 58, 61, 63, 65, 69, 70, 71, 74, 76, 77, 79, 84] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 31, [10, 4, 16], ⟨123, true, (399387/1000000)⟩⟩, ⟨.polynomial 34, [2, 3, 9], ⟨259, true, (88577/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [14, 5, 22, 11, 24, 1, 21], ⟨236, true, (130841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [14, 19, 7, 0, 5, 18, 16], ⟨679, true, (51797/500000)⟩⟩]
def state84 : List Endpoint := [⟨679, true, (51797/500000)⟩, ⟨236, true, (130841/1000000)⟩, ⟨259, true, (88577/200000)⟩, ⟨123, true, (399387/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-22089/62500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-460637/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-399387/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-739977/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-88577/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-180407/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-51797/500000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (22089/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((22089/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (460637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((460637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (399387/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((399387/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (739977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((739977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (88577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((88577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (180407/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((180407/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨679, true, (51797/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((51797/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(207929/500000)), ((31/251),(42083/100000)), ((57917/100000),(220/251)), ((476929/1000000),(220/251)), ((56639/100000),(220/251)), ((320391/500000),(220/251)), ((39049/125000),(110777/200000)), ((43301/200000),(228999/500000)), ((153181/500000),(110777/200000)), ((133993/250000),(156699/200000)), ((744573/1000000),1), ((31/251),(515681/1000000)), ((31/251),(43361/100000)), ((797503/1000000),1)]

def box0 : Box := [((31/251),(207929/500000)), ((31/251),(42083/100000)), ((57917/100000),(220/251)), ((476929/1000000),(220/251)), ((56639/100000),(220/251)), ((320391/500000),(220/251)), ((9761/31250),(110777/200000)), ((43301/200000),(229019/500000)), ((306337/1000000),(110777/200000)), ((535947/1000000),(156699/200000)), ((744491/1000000),1), ((31/251),(523071/1000000)), ((31/251),(43361/100000)), ((398647/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(476929/1000000)⟩, ⟨0,11,false,(523071/1000000)⟩, ⟨1,0,false,(207929/500000)⟩, ⟨2,1,false,(42083/100000)⟩, ⟨2,2,true,(57917/100000)⟩, ⟨3,5,true,(320391/500000)⟩, ⟨4,4,true,(56639/100000)⟩, ⟨4,12,false,(43361/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,10,true,(744573/1000000)⟩, ⟨6,11,false,(515681/1000000)⟩, ⟨7,13,true,(797503/1000000)⟩, ⟨8,8,true,(153181/500000)⟩, ⟨9,9,true,(133993/250000)⟩, ⟨10,6,true,(39049/125000)⟩, ⟨11,7,false,(228999/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-24621189247/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4110890035849/62750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-34143178967/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((312537216701/3921875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-291542207/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-785771682169/6275000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((548900413083/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-104903247741/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-18405656219/200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1537351991/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-331861013083/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-4463391951/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((499086496146279/6300100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (25597537629/31500500000)⟩, ⟨469, false, (10448717937/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨127, false, (5972380859/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6727538377/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11046878677917/50200000000000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5111590988099/12550000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (243242703/787512500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (1122708059/6300100000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (25597537629/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25597537629/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (10448717937/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((10448717937/15750250000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5167447823/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5167447823/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52412513861/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52412513861/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (5177391941/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((5177391941/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5167447823/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5167447823/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (16698271710619/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((16698271710619/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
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
    cap_seed hs (0,3,4) true (25817895549/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25817895549/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (7651828597143/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((7651828597143/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6727538377/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6727538377/63001000000))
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (14256007/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-14256007/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11046878677917/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11046878677917/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (62394311/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-62394311/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5111590988099/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5111590988099/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (243242703/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-243242703/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (14346383369/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-14346383369/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1122708059/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1122708059/6300100000))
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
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
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by simpa [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by
      have h := p.upper_area.1
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 56, 40], ⟨245, true, (18299/62500)⟩⟩, ⟨.polynomial 1, [62, 57, 61, 58, 14], ⟨126, true, (153953/1000000)⟩⟩, ⟨.polynomial 2, [62, 56, 60, 58, 15], ⟨269, true, (68009/500000)⟩⟩, ⟨.polynomial 3, [84, 48, 82, 50, 26], ⟨356, true, (32179/200000)⟩⟩, ⟨.polynomial 4, [70, 52, 67, 54, 21], ⟨138, true, (10937/100000)⟩⟩, ⟨.polynomial 5, [64, 38, 63, 40, 17], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [90, 39, 76, 67, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 7, [87, 38, 77, 54, 27], ⟨139, true, (119347/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (119347/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (10937/100000)⟩, ⟨356, true, (32179/200000)⟩, ⟨269, true, (68009/500000)⟩, ⟨126, true, (153953/1000000)⟩, ⟨245, true, (18299/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 36, 59, 43, 15], ⟨478, true, (109483/1000000)⟩⟩, ⟨.polynomial 9, [67, 40, 2, 46, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 10, [37, 91, 52, 84, 2, 83, 29], ⟨137, true, (68497/500000)⟩⟩, ⟨.polynomial 11, [10, 78, 48, 93, 69, 84, 19], ⟨47, true, (133361/1000000)⟩⟩, ⟨.polynomial 12, [62, 81, 48, 89, 57, 87, 30], ⟨346, true, (130321/1000000)⟩⟩, ⟨.polynomial 13, [93, 69, 58, 98, 92, 70, 29], ⟨16, true, (26693/250000)⟩⟩, ⟨.polynomial 14, [59, 69, 57, 71, 9, 70, 30], ⟨168, true, (98271/1000000)⟩⟩, ⟨.polynomial 15, [100, 60, 71, 95, 98, 62, 30], ⟨56, true, (72229/500000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (72229/500000)⟩, ⟨168, true, (98271/1000000)⟩, ⟨16, true, (26693/250000)⟩, ⟨346, true, (130321/1000000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨137, true, (68497/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (109483/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 11, 85, 66, 91, 61, 39], ⟨468, true, (62391/500000)⟩⟩, ⟨.polynomial 17, [1, 12, 86, 64, 89, 62, 40], ⟨568, true, (29499/200000)⟩⟩, ⟨.polynomial 18, [17, 63, 74, 68, 78, 65, 33], ⟨456, true, (95673/500000)⟩⟩, ⟨.polynomial 19, [79, 8, 72, 69, 78, 64, 34], ⟨467, true, (64337/500000)⟩⟩, ⟨.polynomial 20, [101, 55, 93, 70, 98, 61, 41], ⟨357, true, (178041/1000000)⟩⟩, ⟨.polynomial 21, [94, 55, 89, 62, 93, 56, 42], ⟨578, true, (118369/1000000)⟩⟩, ⟨.polynomial 22, [86, 12, 64, 83, 84, 57, 27], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 23, [109, 55, 84, 96, 107, 62, 44], ⟨257, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨578, true, (118369/1000000)⟩, ⟨357, true, (178041/1000000)⟩, ⟨467, true, (64337/500000)⟩, ⟨456, true, (95673/500000)⟩, ⟨568, true, (29499/200000)⟩, ⟨468, true, (62391/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 50, 14, 77, 17, 4, 35], ⟨167, true, (49137/500000)⟩⟩, ⟨.polynomial 25, [86, 51, 60, 22, 84, 54, 26], ⟨127, true, (155469/1000000)⟩⟩, ⟨.polynomial 26, [107, 53, 100, 68, 106, 56, 29], ⟨79, true, (60047/500000)⟩⟩, ⟨.polynomial 27, [106, 13, 72], ⟨13, true, (73193/250000)⟩⟩, ⟨.polynomial 28, [16, 99, 63], ⟨14, true, (319361/1000000)⟩⟩, ⟨.polynomial 29, [105, 98, 12], ⟨48, true, (155391/500000)⟩⟩, ⟨.polynomial 30, [103, 3, 60], ⟨59, true, (153047/500000)⟩⟩, ⟨.polynomial 31, [96, 29, 76], ⟨123, true, (339953/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (339953/1000000)⟩, ⟨59, true, (153047/500000)⟩, ⟨48, true, (155391/500000)⟩, ⟨14, true, (319361/1000000)⟩, ⟨13, true, (73193/250000)⟩, ⟨79, true, (60047/500000)⟩, ⟨127, true, (155469/1000000)⟩, ⟨167, true, (49137/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [92, 88, 13], ⟨245, true, (188673/500000)⟩⟩, ⟨.polynomial 33, [89, 85, 15], ⟨258, true, (66699/200000)⟩⟩, ⟨.polynomial 34, [10, 11, 64], ⟨259, true, (89751/250000)⟩⟩, ⟨.polynomial 35, [14, 77, 65], ⟨359, true, (364041/1000000)⟩⟩, ⟨.polynomial 36, [71, 16, 11], ⟨146, true, (79987/250000)⟩⟩, ⟨.polynomial 37, [72, 28, 65], ⟨148, true, (295483/1000000)⟩⟩, ⟨.polynomial 38, [18, 32, 64], ⟨469, true, (324913/1000000)⟩⟩, ⟨.polynomial 39, [71, 17, 67], ⟨158, true, (304369/1000000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (304369/1000000)⟩, ⟨469, true, (324913/1000000)⟩, ⟨148, true, (295483/1000000)⟩, ⟨146, true, (79987/250000)⟩, ⟨359, true, (364041/1000000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (66699/200000)⟩, ⟨245, true, (188673/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨158, true, (304369/1000000)⟩, ⟨469, true, (324913/1000000)⟩, ⟨148, true, (295483/1000000)⟩, ⟨146, true, (79987/250000)⟩, ⟨359, true, (364041/1000000)⟩, ⟨259, true, (89751/250000)⟩, ⟨258, true, (66699/200000)⟩, ⟨245, true, (188673/500000)⟩, ⟨123, true, (339953/1000000)⟩, ⟨59, true, (153047/500000)⟩, ⟨48, true, (155391/500000)⟩, ⟨14, true, (319361/1000000)⟩, ⟨13, true, (73193/250000)⟩, ⟨79, true, (60047/500000)⟩, ⟨127, true, (155469/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨578, true, (118369/1000000)⟩, ⟨357, true, (178041/1000000)⟩, ⟨456, true, (95673/500000)⟩, ⟨56, true, (72229/500000)⟩, ⟨168, true, (98271/1000000)⟩, ⟨16, true, (26693/250000)⟩, ⟨346, true, (130321/1000000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨137, true, (68497/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (119347/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (10937/100000)⟩, ⟨356, true, (32179/200000)⟩, ⟨126, true, (153953/1000000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11046878677917/50200000000000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 71, 72, 75, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 96, 98, 100, 101, 103, 109, 110, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 55], ⟨248, true, (31389/250000)⟩⟩, ⟨.polynomial 41, [13, 53], ⟨17, true, (2691/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 25, 86, 89, 84, 20, 65], ⟨567, true, (102649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 70, 25, 90, 13, 73, 5], ⟨468, true, (7611/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [55, 64, 2, 28, 89, 74, 33], ⟨378, true, (95899/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [56, 65, 3, 29, 14, 66, 63], ⟨579, true, (59659/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 65, 4, 88, 96, 81, 37], ⟨267, true, (25397/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 66, 5, 89, 17, 69, 9], ⟨478, true, (7611/50000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (7611/50000)⟩, ⟨267, true, (25397/250000)⟩, ⟨579, true, (59659/500000)⟩, ⟨378, true, (95899/1000000)⟩, ⟨468, true, (7611/50000)⟩, ⟨567, true, (102649/1000000)⟩, ⟨17, true, (2691/25000)⟩, ⟨248, true, (31389/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 2, 21, 90, 100, 15, 84], ⟨247, true, (355373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [58, 3, 22, 91, 93, 28, 10], ⟨467, true, (71787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 31, 90, 32, 103, 18, 89], ⟨236, true, (247/2000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 41, 86, 0, 100, 97, 93], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [57, 79, 43, 1, 18, 80, 12], ⟨568, true, (4161/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 80, 44, 2, 86, 8, 70], ⟨678, true, (23977/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 81, 45, 3, 30, 79, 70], ⟨679, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [59, 81, 8, 4, 43, 42, 71], ⟨169, true, (49099/500000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (49099/500000)⟩, ⟨679, true, (3953/40000)⟩, ⟨678, true, (23977/200000)⟩, ⟨568, true, (4161/25000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (247/2000)⟩, ⟨467, true, (71787/500000)⟩, ⟨247, true, (355373/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 35, 91, 93, 107, 27, 99], ⟨16, true, (30129/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 36, 92, 94, 93, 22], ⟨269, true, (73601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [61, 37, 93, 95, 60, 82], ⟨146, false, (307087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [62, 38, 94, 96, 60, 80], ⟨469, false, (309219/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 23, 51, 97, 99, 90, 49], ⟨368, true, (5921/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [63, 81, 35, 12, 68, 66], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 82, 36, 13, 101, 92, 51], ⟨378, true, (99637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [65, 83, 37, 14, 99, 49], ⟨479, true, (14157/125000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (14157/125000)⟩, ⟨378, true, (99637/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (5921/62500)⟩, ⟨469, false, (309219/500000)⟩, ⟨146, false, (307087/500000)⟩, ⟨269, true, (73601/500000)⟩, ⟨16, true, (30129/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 84, 49, 95, 28, 85, 82], ⟨579, true, (60879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 1, 90, 96, 92, 28, 9], ⟨167, true, (120127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 1, 91, 44, 38, 109, 107], ⟨17, true, (5931/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 1, 17, 87, 119, 118, 117], ⟨27, true, (129379/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [8, 13, 4, 18, 106, 59, 56], ⟨127, true, (2537/12500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 14, 5, 19, 105, 11], ⟨279, true, (137857/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 87, 47, 89, 60, 97, 9], ⟨367, true, (100969/1000000)⟩⟩, ⟨.polynomial 42, [24, 5], ⟨124, true, (145713/200000)⟩⟩]
def state8 : List Endpoint := [⟨124, true, (145713/200000)⟩, ⟨367, true, (100969/1000000)⟩, ⟨279, true, (137857/1000000)⟩, ⟨127, true, (2537/12500)⟩, ⟨27, true, (129379/1000000)⟩, ⟨17, true, (5931/40000)⟩, ⟨167, true, (120127/1000000)⟩, ⟨579, true, (60879/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨124, true, (145713/200000)⟩, ⟨367, true, (100969/1000000)⟩, ⟨279, true, (137857/1000000)⟩, ⟨127, true, (2537/12500)⟩, ⟨27, true, (129379/1000000)⟩, ⟨17, true, (5931/40000)⟩, ⟨167, true, (120127/1000000)⟩, ⟨579, true, (60879/500000)⟩, ⟨479, true, (14157/125000)⟩, ⟨378, true, (99637/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (5921/62500)⟩, ⟨469, false, (309219/500000)⟩, ⟨146, false, (307087/500000)⟩, ⟨16, true, (30129/200000)⟩, ⟨679, true, (3953/40000)⟩, ⟨678, true, (23977/200000)⟩, ⟨568, true, (4161/25000)⟩, ⟨67, true, (28993/250000)⟩, ⟨236, true, (247/2000)⟩, ⟨247, true, (355373/1000000)⟩, ⟨478, true, (7611/50000)⟩, ⟨267, true, (25397/250000)⟩, ⟨468, true, (7611/50000)⟩, ⟨567, true, (102649/1000000)⟩, ⟨248, true, (31389/250000)⟩, ⟨245, true, (188673/500000)⟩, ⟨79, true, (60047/500000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (72229/500000)⟩, ⟨47, true, (133361/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨356, true, (32179/200000)⟩, ⟨126, true, (153953/1000000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 31, 39, 45, 47, 52, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 106, 107, 109, 111, 112, 113, 114, 116, 117, 119, 120, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [22, 15], ⟨249, true, (707263/1000000)⟩⟩, ⟨.polynomial 44, [82, 15, 68], ⟨13, true, (67329/200000)⟩⟩, ⟨.polynomial 45, [83, 20, 3], ⟨37, true, (309941/1000000)⟩⟩, ⟨.polynomial 46, [82, 79, 26], ⟨48, true, (16911/50000)⟩⟩, ⟨.polynomial 47, [34, 31, 12], ⟨49, true, (366711/1000000)⟩⟩, ⟨.polynomial 48, [83, 10, 65], ⟨15, true, (13371/40000)⟩⟩, ⟨.polynomial 49, [35, 82, 23], ⟨58, true, (201949/500000)⟩⟩, ⟨.polynomial 50, [25, 83, 23], ⟨78, true, (328857/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (328857/1000000)⟩, ⟨58, true, (201949/500000)⟩, ⟨15, true, (13371/40000)⟩, ⟨49, true, (366711/1000000)⟩, ⟨48, true, (16911/50000)⟩, ⟨37, true, (309941/1000000)⟩, ⟨13, true, (67329/200000)⟩, ⟨249, true, (707263/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [27, 81, 41], ⟨235, true, (75479/200000)⟩⟩, ⟨.polynomial 52, [28, 43, 76], ⟨123, true, (370453/1000000)⟩⟩, ⟨.polynomial 53, [29, 32, 11], ⟨237, true, (326057/1000000)⟩⟩, ⟨.polynomial 54, [56, 14, 72], ⟨247, false, (116107/200000)⟩⟩, ⟨.polynomial 55, [40, 15, 72], ⟨125, true, (427619/1000000)⟩⟩, ⟨.polynomial 56, [86, 85, 30], ⟨258, true, (8811/25000)⟩⟩, ⟨.polynomial 57, [42, 16, 21], ⟨259, true, (195637/500000)⟩⟩, ⟨.polynomial 58, [76, 36, 73], ⟨148, true, (16911/50000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (16911/50000)⟩, ⟨259, true, (195637/500000)⟩, ⟨258, true, (8811/25000)⟩, ⟨125, true, (427619/1000000)⟩, ⟨247, false, (116107/200000)⟩, ⟨237, true, (326057/1000000)⟩, ⟨123, true, (370453/1000000)⟩, ⟨235, true, (75479/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [40, 23, 31], ⟨569, true, (10101/31250)⟩⟩, ⟨.polynomial 60, [102, 49, 101, 16, 62], ⟨29, true, (105983/1000000)⟩⟩, ⟨.polynomial 61, [8, 43, 93, 18, 58], ⟨234, true, (68677/500000)⟩⟩, ⟨.polynomial 1, [19, 92, 93, 6, 65], ⟨126, true, (80813/500000)⟩⟩, ⟨.polynomial 2, [94, 5, 19, 93, 66], ⟨269, true, (153567/1000000)⟩⟩, ⟨.polynomial 4, [11, 91, 96, 92, 70], ⟨138, true, (122257/1000000)⟩⟩, ⟨.polynomial 62, [3, 6, 22, 92, 61], ⟨248, true, (26061/200000)⟩⟩, ⟨.polynomial 6, [107, 54, 100, 23, 76], ⟨129, true, (25513/250000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (25513/250000)⟩, ⟨248, true, (26061/200000)⟩, ⟨138, true, (122257/1000000)⟩, ⟨269, true, (153567/1000000)⟩, ⟨126, true, (80813/500000)⟩, ⟨234, true, (68677/500000)⟩, ⟨29, true, (105983/1000000)⟩, ⟨569, true, (10101/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [22, 83, 101, 93, 76], ⟨139, true, (12747/100000)⟩⟩, ⟨.polynomial 9, [24, 84, 1, 87, 66], ⟨149, true, (24989/250000)⟩⟩, ⟨.polynomial 10, [83, 108, 92, 20, 1, 104, 77], ⟨137, true, (145927/1000000)⟩⟩, ⟨.polynomial 63, [53, 32, 92, 31, 27, 105, 70], ⟨47, true, (2661/15625)⟩⟩, ⟨.polynomial 14, [95, 14, 39, 15, 6, 101, 76], ⟨168, true, (112429/1000000)⟩⟩, ⟨.polynomial 18, [55, 96, 102, 100, 103, 98, 76], ⟨456, true, (203261/1000000)⟩⟩, ⟨.polynomial 19, [104, 3, 52, 101, 50, 97, 77], ⟨467, true, (36791/250000)⟩⟩, ⟨.polynomial 64, [31, 42, 15, 50, 8, 98, 71], ⟨346, true, (7387/50000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (7387/50000)⟩, ⟨467, true, (36791/250000)⟩, ⟨456, true, (203261/1000000)⟩, ⟨168, true, (112429/1000000)⟩, ⟨47, true, (2661/15625)⟩, ⟨137, true, (145927/1000000)⟩, ⟨149, true, (24989/250000)⟩, ⟨139, true, (12747/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [114, 93, 110, 103, 29, 97, 85], ⟨357, true, (45779/250000)⟩⟩, ⟨.polynomial 21, [111, 17, 25, 98, 26, 94, 86], ⟨578, true, (36399/250000)⟩⟩, ⟨.polynomial 65, [56, 8, 49, 34, 13, 95, 47], ⟨279, true, (78509/500000)⟩⟩, ⟨.polynomial 66, [120, 18, 30, 108, 17, 5, 79], ⟨56, true, (20797/125000)⟩⟩, ⟨.polynomial 23, [121, 96, 36, 114, 120, 100, 89], ⟨257, true, (16991/125000)⟩⟩, ⟨.polynomial 67, [63, 94, 99, 40, 22, 98, 81], ⟨157, true, (103089/1000000)⟩⟩, ⟨.polynomial 26, [120, 95, 32, 104, 36, 45, 75], ⟨79, true, (143121/1000000)⟩⟩, ⟨.polynomial 28, [11, 44, 100], ⟨14, true, (411579/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (411579/1000000)⟩, ⟨79, true, (143121/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨257, true, (16991/125000)⟩, ⟨56, true, (20797/125000)⟩, ⟨279, true, (78509/500000)⟩, ⟨578, true, (36399/250000)⟩, ⟨357, true, (45779/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (411579/1000000)⟩, ⟨79, true, (143121/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨257, true, (16991/125000)⟩, ⟨56, true, (20797/125000)⟩, ⟨279, true, (78509/500000)⟩, ⟨578, true, (36399/250000)⟩, ⟨357, true, (45779/250000)⟩, ⟨346, true, (7387/50000)⟩, ⟨467, true, (36791/250000)⟩, ⟨456, true, (203261/1000000)⟩, ⟨168, true, (112429/1000000)⟩, ⟨47, true, (2661/15625)⟩, ⟨149, true, (24989/250000)⟩, ⟨139, true, (12747/100000)⟩, ⟨129, true, (25513/250000)⟩, ⟨138, true, (122257/1000000)⟩, ⟨126, true, (80813/500000)⟩, ⟨569, true, (10101/31250)⟩, ⟨148, true, (16911/50000)⟩, ⟨258, true, (8811/25000)⟩, ⟨247, false, (116107/200000)⟩, ⟨237, true, (326057/1000000)⟩, ⟨235, true, (75479/200000)⟩, ⟨78, true, (328857/1000000)⟩, ⟨48, true, (16911/50000)⟩, ⟨37, true, (309941/1000000)⟩, ⟨249, true, (707263/1000000)⟩, ⟨124, true, (145713/200000)⟩, ⟨367, true, (100969/1000000)⟩, ⟨127, true, (2537/12500)⟩, ⟨27, true, (129379/1000000)⟩, ⟨17, true, (5931/40000)⟩, ⟨167, true, (120127/1000000)⟩, ⟨579, true, (60879/500000)⟩, ⟨378, true, (99637/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨146, false, (307087/500000)⟩, ⟨16, true, (30129/200000)⟩, ⟨236, true, (247/2000)⟩, ⟨356, true, (32179/200000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 23, 24, 26, 28, 29, 31, 32, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 59, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [83, 32, 2], ⟨15, true, (86091/250000)⟩⟩, ⟨.polynomial 31, [41, 18, 73], ⟨123, true, (189063/500000)⟩⟩, ⟨.polynomial 32, [81, 80, 12], ⟨245, true, (389261/1000000)⟩⟩, ⟨.polynomial 69, [6, 33, 5], ⟨125, true, (441977/1000000)⟩⟩, ⟨.polynomial 34, [7, 9, 38], ⟨259, true, (25919/62500)⟩⟩, ⟨.polynomial 36, [71, 14, 38], ⟨146, true, (360291/1000000)⟩⟩, ⟨.polynomial 39, [8, 12, 70], ⟨158, true, (68337/200000)⟩⟩, ⟨.polynomial 40, [32, 69], ⟨248, true, (136641/1000000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (136641/1000000)⟩, ⟨158, true, (68337/200000)⟩, ⟨146, true, (360291/1000000)⟩, ⟨259, true, (25919/62500)⟩, ⟨125, true, (441977/1000000)⟩, ⟨245, true, (389261/1000000)⟩, ⟨123, true, (189063/500000)⟩, ⟨15, true, (86091/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [30, 29], ⟨234, true, (5641/40000)⟩⟩, ⟨.polynomial 71, [8], ⟨13, true, (86091/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 18, 94, 96, 93, 17, 79], ⟨567, true, (4129/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [71, 83, 50, 97, 36, 86, 30], ⟨468, true, (40527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 84, 51, 98, 36, 47, 76], ⟨678, true, (127749/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 15, 45, 96, 103, 10, 41], ⟨247, true, (4589/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 16, 46, 97, 102, 92, 31], ⟨267, true, (10267/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 17, 47, 98, 99, 25, 9], ⟨467, true, (31087/200000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (31087/200000)⟩, ⟨267, true, (10267/100000)⟩, ⟨247, true, (4589/12500)⟩, ⟨678, true, (127749/1000000)⟩, ⟨468, true, (40527/250000)⟩, ⟨567, true, (4129/40000)⟩, ⟨13, true, (86091/250000)⟩, ⟨234, true, (5641/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 18, 48, 99, 41, 84, 35], ⟨478, true, (165857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 28, 98, 56, 108, 15, 97], ⟨236, true, (25643/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 59, 96, 0, 49, 44, 101], ⟨67, true, (127567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [72, 91, 36, 1, 42, 93], ⟨356, true, (163517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 92, 37, 2, 40, 93, 13], ⟨568, true, (177869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 93, 38, 3, 26, 92, 84], ⟨679, true, (5101/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [58, 51, 7, 4, 37, 36, 85], ⟨169, true, (100547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 33, 101, 102, 112, 23, 22], ⟨16, true, (172673/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (172673/1000000)⟩, ⟨169, true, (100547/1000000)⟩, ⟨679, true, (5101/50000)⟩, ⟨568, true, (177869/1000000)⟩, ⟨356, true, (163517/1000000)⟩, ⟨67, true, (127567/1000000)⟩, ⟨236, true, (25643/200000)⟩, ⟨478, true, (165857/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [76, 34, 102, 103, 52, 20], ⟨126, true, (163633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 19, 0, 104, 105, 100, 41], ⟨368, true, (12013/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [77, 92, 56, 12, 17, 102], ⟨347, true, (223201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 93, 57, 13, 107, 102, 43], ⟨378, true, (52627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [79, 94, 58, 14, 25, 98], ⟨457, true, (11629/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 95, 59, 15, 56, 42], ⟨479, true, (11691/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 96, 60, 16, 25, 97, 95], ⟨579, true, (63567/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 1, 102, 4, 103, 25, 8], ⟨167, true, (1567/12500)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (1567/12500)⟩, ⟨579, true, (63567/500000)⟩, ⟨479, true, (11691/100000)⟩, ⟨457, true, (11629/125000)⟩, ⟨378, true, (52627/500000)⟩, ⟨347, true, (223201/1000000)⟩, ⟨368, true, (12013/125000)⟩, ⟨126, true, (163633/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (1567/12500)⟩, ⟨579, true, (63567/500000)⟩, ⟨479, true, (11691/100000)⟩, ⟨457, true, (11629/125000)⟩, ⟨378, true, (52627/500000)⟩, ⟨368, true, (12013/125000)⟩, ⟨126, true, (163633/1000000)⟩, ⟨16, true, (172673/1000000)⟩, ⟨679, true, (5101/50000)⟩, ⟨568, true, (177869/1000000)⟩, ⟨356, true, (163517/1000000)⟩, ⟨67, true, (127567/1000000)⟩, ⟨236, true, (25643/200000)⟩, ⟨478, true, (165857/1000000)⟩, ⟨467, true, (31087/200000)⟩, ⟨267, true, (10267/100000)⟩, ⟨247, true, (4589/12500)⟩, ⟨678, true, (127749/1000000)⟩, ⟨468, true, (40527/250000)⟩, ⟨567, true, (4129/40000)⟩, ⟨13, true, (86091/250000)⟩, ⟨248, true, (136641/1000000)⟩, ⟨245, true, (389261/1000000)⟩, ⟨15, true, (86091/250000)⟩, ⟨79, true, (143121/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨257, true, (16991/125000)⟩, ⟨56, true, (20797/125000)⟩, ⟨279, true, (78509/500000)⟩, ⟨578, true, (36399/250000)⟩, ⟨357, true, (45779/250000)⟩, ⟨47, true, (2661/15625)⟩, ⟨149, true, (24989/250000)⟩, ⟨129, true, (25513/250000)⟩, ⟨569, true, (10101/31250)⟩, ⟨124, true, (145713/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨146, false, (307087/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 31, 33, 34, 35, 36, 37, 38, 39, 44, 45, 47, 50, 60, 68, 69, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 1, 67, 30, 20, 23, 78], ⟨17, true, (33297/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [39, 1, 15, 64, 87, 86, 85], ⟨27, true, (32741/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 2, 16, 65, 66, 64, 36], ⟨579, true, (63931/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [40, 11, 5, 17, 38, 9, 36], ⟨127, true, (43409/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 65, 33, 29, 14, 72, 9], ⟨367, true, (12683/125000)⟩⟩, ⟨.polynomial 42, [20, 5], ⟨124, true, (4593/6250)⟩⟩, ⟨.polynomial 43, [21, 14], ⟨249, true, (35577/50000)⟩⟩, ⟨.polynomial 44, [89, 14, 75], ⟨13, true, (358673/1000000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (358673/1000000)⟩, ⟨249, true, (35577/50000)⟩, ⟨124, true, (4593/6250)⟩, ⟨367, true, (12683/125000)⟩, ⟨127, true, (43409/200000)⟩, ⟨579, true, (63931/500000)⟩, ⟨27, true, (32741/250000)⟩, ⟨17, true, (33297/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [90, 19, 3], ⟨37, true, (322031/1000000)⟩⟩, ⟨.polynomial 46, [89, 86, 27], ⟨48, true, (87027/250000)⟩⟩, ⟨.polynomial 47, [41, 34, 12], ⟨49, true, (86067/200000)⟩⟩, ⟨.polynomial 48, [90, 10, 36], ⟨15, true, (181287/500000)⟩⟩, ⟨.polynomial 49, [39, 89, 21], ⟨58, true, (87449/200000)⟩⟩, ⟨.polynomial 50, [24, 90, 30], ⟨78, true, (87079/250000)⟩⟩, ⟨.polynomial 52, [26, 20, 82], ⟨123, true, (24053/62500)⟩⟩, ⟨.polynomial 53, [27, 30, 10], ⟨237, true, (332349/1000000)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (332349/1000000)⟩, ⟨123, true, (24053/62500)⟩, ⟨78, true, (87079/250000)⟩, ⟨58, true, (87449/200000)⟩, ⟨15, true, (181287/500000)⟩, ⟨49, true, (86067/200000)⟩, ⟨48, true, (87027/250000)⟩, ⟨37, true, (322031/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [64, 12, 79], ⟨247, false, (11329/20000)⟩⟩, ⟨.polynomial 55, [43, 13, 42], ⟨125, true, (228031/500000)⟩⟩, ⟨.polynomial 56, [92, 91, 27], ⟨258, true, (363869/1000000)⟩⟩, ⟨.polynomial 57, [45, 47, 16], ⟨259, true, (52601/125000)⟩⟩, ⟨.polynomial 72, [83, 34, 20], ⟨146, true, (74759/200000)⟩⟩, ⟨.polynomial 58, [84, 34, 82], ⟨148, true, (351857/1000000)⟩⟩, ⟨.polynomial 73, [47, 41, 22], ⟨156, true, (165837/500000)⟩⟩, ⟨.polynomial 59, [42, 20, 31], ⟨569, true, (333107/1000000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (333107/1000000)⟩, ⟨156, true, (165837/500000)⟩, ⟨148, true, (351857/1000000)⟩, ⟨146, true, (74759/200000)⟩, ⟨259, true, (52601/125000)⟩, ⟨258, true, (363869/1000000)⟩, ⟨125, true, (228031/500000)⟩, ⟨247, false, (11329/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [110, 57, 109, 17, 72], ⟨29, true, (53991/500000)⟩⟩, ⟨.polynomial 2, [100, 5, 18, 99, 74], ⟨269, true, (79147/500000)⟩⟩, ⟨.polynomial 74, [20, 41, 101, 22, 9], ⟨126, true, (2638/15625)⟩⟩, ⟨.polynomial 4, [12, 98, 103, 99, 79], ⟨138, true, (24857/200000)⟩⟩, ⟨.polynomial 5, [44, 60, 21, 91, 76], ⟨479, true, (29341/250000)⟩⟩, ⟨.polynomial 6, [114, 61, 107, 23, 85], ⟨129, true, (25777/250000)⟩⟩, ⟨.polynomial 7, [22, 92, 108, 100, 85], ⟨139, true, (65287/500000)⟩⟩, ⟨.polynomial 9, [24, 93, 1, 95, 75], ⟨149, true, (20123/200000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (20123/200000)⟩, ⟨139, true, (65287/500000)⟩, ⟨129, true, (25777/250000)⟩, ⟨479, true, (29341/250000)⟩, ⟨138, true, (24857/200000)⟩, ⟨126, true, (2638/15625)⟩, ⟨269, true, (79147/500000)⟩, ⟨29, true, (53991/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [54, 31, 98, 30, 26, 111, 78], ⟨47, true, (36411/200000)⟩⟩, ⟨.polynomial 75, [103, 110, 10, 114, 101, 20, 86], ⟨356, true, (41279/250000)⟩⟩, ⟨.polynomial 14, [102, 15, 39, 16, 6, 108, 85], ⟨168, true, (59249/500000)⟩⟩, ⟨.polynomial 18, [57, 103, 109, 107, 110, 105, 85], ⟨456, true, (10247/50000)⟩⟩, ⟨.polynomial 64, [30, 41, 14, 48, 57, 104, 79], ⟨346, true, (77197/500000)⟩⟩, ⟨.polynomial 20, [120, 100, 116, 109, 28, 103, 93], ⟨357, true, (185099/1000000)⟩⟩, ⟨.polynomial 21, [117, 16, 24, 104, 25, 101, 94], ⟨578, true, (154591/1000000)⟩⟩, ⟨.polynomial 65, [54, 7, 47, 33, 13, 102, 77], ⟨279, true, (162859/1000000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (162859/1000000)⟩, ⟨578, true, (154591/1000000)⟩, ⟨357, true, (185099/1000000)⟩, ⟨346, true, (77197/500000)⟩, ⟨456, true, (10247/50000)⟩, ⟨168, true, (59249/500000)⟩, ⟨356, true, (41279/250000)⟩, ⟨47, true, (36411/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (162859/1000000)⟩, ⟨578, true, (154591/1000000)⟩, ⟨357, true, (185099/1000000)⟩, ⟨346, true, (77197/500000)⟩, ⟨456, true, (10247/50000)⟩, ⟨168, true, (59249/500000)⟩, ⟨356, true, (41279/250000)⟩, ⟨47, true, (36411/200000)⟩, ⟨149, true, (20123/200000)⟩, ⟨139, true, (65287/500000)⟩, ⟨129, true, (25777/250000)⟩, ⟨479, true, (29341/250000)⟩, ⟨138, true, (24857/200000)⟩, ⟨126, true, (2638/15625)⟩, ⟨29, true, (53991/500000)⟩, ⟨569, true, (333107/1000000)⟩, ⟨148, true, (351857/1000000)⟩, ⟨146, true, (74759/200000)⟩, ⟨259, true, (52601/125000)⟩, ⟨258, true, (363869/1000000)⟩, ⟨247, false, (11329/20000)⟩, ⟨237, true, (332349/1000000)⟩, ⟨78, true, (87079/250000)⟩, ⟨15, true, (181287/500000)⟩, ⟨49, true, (86067/200000)⟩, ⟨48, true, (87027/250000)⟩, ⟨13, true, (358673/1000000)⟩, ⟨249, true, (35577/50000)⟩, ⟨124, true, (4593/6250)⟩, ⟨367, true, (12683/125000)⟩, ⟨127, true, (43409/200000)⟩, ⟨579, true, (63931/500000)⟩, ⟨27, true, (32741/250000)⟩, ⟨17, true, (33297/200000)⟩, ⟨457, true, (11629/125000)⟩, ⟨378, true, (52627/500000)⟩, ⟨16, true, (172673/1000000)⟩, ⟨679, true, (5101/50000)⟩, ⟨236, true, (25643/200000)⟩, ⟨467, true, (31087/200000)⟩, ⟨245, true, (389261/1000000)⟩, ⟨157, true, (103089/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 43, 44, 47, 48, 52, 54, 62, 65, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [91, 15, 24, 79, 14, 4, 52], ⟨56, true, (176941/1000000)⟩⟩, ⟨.polynomial 23, [92, 42, 29, 85, 91, 35, 62], ⟨257, true, (2809/20000)⟩⟩, ⟨.polynomial 67, [42, 67, 71, 32, 20, 70, 54], ⟨157, true, (108981/1000000)⟩⟩, ⟨.polynomial 26, [91, 68, 26, 75, 29, 34, 49], ⟨79, true, (75841/500000)⟩⟩, ⟨.polynomial 28, [11, 37, 72], ⟨14, true, (22077/50000)⟩⟩, ⟨.polynomial 68, [89, 38, 2], ⟨15, true, (184233/500000)⟩⟩, ⟨.polynomial 76, [44, 85, 12], ⟨235, true, (386331/1000000)⟩⟩, ⟨.polynomial 31, [45, 20, 80], ⟨123, true, (390047/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (390047/1000000)⟩, ⟨235, true, (386331/1000000)⟩, ⟨15, true, (184233/500000)⟩, ⟨14, true, (22077/50000)⟩, ⟨79, true, (75841/500000)⟩, ⟨157, true, (108981/1000000)⟩, ⟨257, true, (2809/20000)⟩, ⟨56, true, (176941/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [88, 87, 12], ⟨245, true, (19547/50000)⟩⟩, ⟨.polynomial 34, [7, 9, 40], ⟨259, true, (431171/1000000)⟩⟩, ⟨.polynomial 38, [49, 21, 47], ⟨469, true, (374819/1000000)⟩⟩, ⟨.polynomial 39, [8, 12, 77], ⟨158, true, (89143/250000)⟩⟩, ⟨.polynomial 40, [37, 76], ⟨248, true, (28127/200000)⟩⟩, ⟨.polynomial 70, [34, 33], ⟨234, true, (74161/500000)⟩⟩, ⟨.polynomial 71, [8], ⟨13, true, (184233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 18, 100, 102, 99, 17, 49], ⟨567, true, (51727/500000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (51727/500000)⟩, ⟨13, true, (184233/500000)⟩, ⟨234, true, (74161/500000)⟩, ⟨248, true, (28127/200000)⟩, ⟨158, true, (89143/250000)⟩, ⟨469, true, (374819/1000000)⟩, ⟨259, true, (431171/1000000)⟩, ⟨245, true, (19547/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 89, 52, 103, 41, 92, 32], ⟨468, true, (165423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 90, 53, 104, 39, 52, 83], ⟨678, true, (66091/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [78, 15, 51, 102, 109, 9, 46], ⟨247, true, (14859/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [79, 16, 52, 103, 108, 98, 32], ⟨267, true, (20737/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 17, 53, 104, 105, 24, 37], ⟨467, true, (40201/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [81, 18, 54, 105, 46, 91, 37], ⟨478, true, (429/2500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [80, 27, 104, 58, 114, 14, 103], ⟨236, true, (129687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [78, 96, 36, 0, 16, 98], ⟨356, true, (166043/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (166043/1000000)⟩, ⟨236, true, (129687/1000000)⟩, ⟨478, true, (429/2500)⟩, ⟨467, true, (40201/250000)⟩, ⟨267, true, (20737/200000)⟩, ⟨247, true, (14859/40000)⟩, ⟨678, true, (66091/500000)⟩, ⟨468, true, (165423/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [79, 97, 37, 1, 43, 98, 12], ⟨568, true, (2287/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 98, 38, 2, 25, 97, 90], ⟨679, true, (102843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [68, 55, 6, 3, 36, 35, 91], ⟨169, true, (101341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 31, 106, 107, 117, 22, 21], ⟨16, true, (180231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 32, 107, 108, 55, 18], ⟨269, true, (79871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 46, 42, 109, 110, 105, 41], ⟨368, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [83, 98, 60, 11, 83], ⟨127, false, (20601/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [84, 99, 61, 12, 17, 108], ⟨347, true, (113223/500000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (113223/500000)⟩, ⟨127, false, (20601/50000)⟩, ⟨368, true, (96319/1000000)⟩, ⟨269, true, (79871/500000)⟩, ⟨16, true, (180231/1000000)⟩, ⟨169, true, (101341/1000000)⟩, ⟨679, true, (102843/1000000)⟩, ⟨568, true, (2287/12500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨347, true, (113223/500000)⟩, ⟨127, false, (20601/50000)⟩, ⟨368, true, (96319/1000000)⟩, ⟨269, true, (79871/500000)⟩, ⟨16, true, (180231/1000000)⟩, ⟨169, true, (101341/1000000)⟩, ⟨679, true, (102843/1000000)⟩, ⟨568, true, (2287/12500)⟩, ⟨356, true, (166043/1000000)⟩, ⟨236, true, (129687/1000000)⟩, ⟨478, true, (429/2500)⟩, ⟨467, true, (40201/250000)⟩, ⟨267, true, (20737/200000)⟩, ⟨247, true, (14859/40000)⟩, ⟨678, true, (66091/500000)⟩, ⟨468, true, (165423/1000000)⟩, ⟨567, true, (51727/500000)⟩, ⟨13, true, (184233/500000)⟩, ⟨248, true, (28127/200000)⟩, ⟨469, true, (374819/1000000)⟩, ⟨259, true, (431171/1000000)⟩, ⟨245, true, (19547/50000)⟩, ⟨15, true, (184233/500000)⟩, ⟨79, true, (75841/500000)⟩, ⟨157, true, (108981/1000000)⟩, ⟨257, true, (2809/20000)⟩, ⟨56, true, (176941/1000000)⟩, ⟨279, true, (162859/1000000)⟩, ⟨578, true, (154591/1000000)⟩, ⟨357, true, (185099/1000000)⟩, ⟨47, true, (36411/200000)⟩, ⟨149, true, (20123/200000)⟩, ⟨129, true, (25777/250000)⟩, ⟨138, true, (24857/200000)⟩, ⟨569, true, (333107/1000000)⟩, ⟨146, true, (74759/200000)⟩, ⟨247, false, (11329/20000)⟩, ⟨78, true, (87079/250000)⟩, ⟨249, true, (35577/50000)⟩, ⟨124, true, (4593/6250)⟩, ⟨127, true, (43409/200000)⟩, ⟨27, true, (32741/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 39, 40, 42, 44, 47, 49, 52, 54, 59, 60, 62, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 68, 40, 13, 81, 76, 33], ⟨378, true, (106259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [54, 69, 41, 14, 22, 72], ⟨457, true, (1466/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 70, 42, 15, 40, 33], ⟨479, true, (5907/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 71, 43, 16, 23, 72, 70], ⟨579, true, (128881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 15, 16, 84, 43, 44], ⟨126, true, (170149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 24, 8, 85, 58, 36], ⟨146, false, (613077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [56, 13, 84, 85, 47, 90, 43], ⟨67, true, (26069/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 4, 79, 7, 80, 42, 12], ⟨167, true, (6357/50000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (6357/50000)⟩, ⟨67, true, (26069/200000)⟩, ⟨146, false, (613077/1000000)⟩, ⟨126, true, (170149/1000000)⟩, ⟨579, true, (128881/1000000)⟩, ⟨479, true, (5907/50000)⟩, ⟨457, true, (1466/15625)⟩, ⟨378, true, (106259/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [53, 4, 80, 37, 25, 30, 91], ⟨17, true, (17417/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 1, 20, 77, 100, 99, 98], ⟨27, true, (32893/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 2, 21, 78, 79, 77, 44], ⟨579, true, (64711/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [54, 17, 8, 22, 50, 6, 43], ⟨127, true, (8839/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 78, 40, 36, 20, 85, 14], ⟨367, true, (25451/250000)⟩⟩, ⟨.polynomial 42, [25, 5], ⟨124, true, (29507/40000)⟩⟩, ⟨.polynomial 43, [26, 20], ⟨249, true, (356689/500000)⟩⟩, ⟨.polynomial 45, [102, 8, 2], ⟨37, true, (325149/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (325149/1000000)⟩, ⟨249, true, (356689/500000)⟩, ⟨124, true, (29507/40000)⟩, ⟨367, true, (25451/250000)⟩, ⟨127, true, (8839/40000)⟩, ⟨579, true, (64711/500000)⟩, ⟨27, true, (32893/250000)⟩, ⟨17, true, (17417/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [101, 98, 31], ⟨48, true, (351423/1000000)⟩⟩, ⟨.polynomial 47, [47, 40, 14], ⟨49, true, (451877/1000000)⟩⟩, ⟨.polynomial 48, [102, 9, 42], ⟨15, true, (376151/1000000)⟩⟩, ⟨.polynomial 49, [45, 101, 26], ⟨58, true, (452901/1000000)⟩⟩, ⟨.polynomial 50, [13, 102, 34], ⟨78, true, (355527/1000000)⟩⟩, ⟨.polynomial 52, [30, 16, 94], ⟨123, true, (98209/250000)⟩⟩, ⟨.polynomial 53, [31, 34, 9], ⟨237, true, (41897/125000)⟩⟩, ⟨.polynomial 54, [76, 11, 91], ⟨247, false, (14063/25000)⟩⟩]
def state29 : List Endpoint := [⟨247, false, (14063/25000)⟩, ⟨237, true, (41897/125000)⟩, ⟨123, true, (98209/250000)⟩, ⟨78, true, (355527/1000000)⟩, ⟨58, true, (452901/1000000)⟩, ⟨15, true, (376151/1000000)⟩, ⟨49, true, (451877/1000000)⟩, ⟨48, true, (351423/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [49, 12, 48], ⟨125, true, (235203/500000)⟩⟩, ⟨.polynomial 56, [104, 103, 32], ⟨258, true, (1153/3125)⟩⟩, ⟨.polynomial 57, [51, 53, 15], ⟨259, true, (432731/1000000)⟩⟩, ⟨.polynomial 72, [95, 38, 19], ⟨146, true, (23809/62500)⟩⟩, ⟨.polynomial 58, [96, 38, 94], ⟨148, true, (447/1250)⟩⟩, ⟨.polynomial 73, [53, 45, 21], ⟨156, true, (13583/40000)⟩⟩, ⟨.polynomial 59, [46, 19, 36], ⟨569, true, (335719/1000000)⟩⟩, ⟨.polynomial 60, [122, 63, 121, 16, 84], ⟨29, true, (108513/1000000)⟩⟩]
def state30 : List Endpoint := [⟨29, true, (108513/1000000)⟩, ⟨569, true, (335719/1000000)⟩, ⟨156, true, (13583/40000)⟩, ⟨148, true, (447/1250)⟩, ⟨146, true, (23809/62500)⟩, ⟨259, true, (432731/1000000)⟩, ⟨258, true, (1153/3125)⟩, ⟨125, true, (235203/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨29, true, (108513/1000000)⟩, ⟨569, true, (335719/1000000)⟩, ⟨156, true, (13583/40000)⟩, ⟨148, true, (447/1250)⟩, ⟨146, true, (23809/62500)⟩, ⟨259, true, (432731/1000000)⟩, ⟨258, true, (1153/3125)⟩, ⟨125, true, (235203/500000)⟩, ⟨247, false, (14063/25000)⟩, ⟨237, true, (41897/125000)⟩, ⟨123, true, (98209/250000)⟩, ⟨78, true, (355527/1000000)⟩, ⟨58, true, (452901/1000000)⟩, ⟨15, true, (376151/1000000)⟩, ⟨49, true, (451877/1000000)⟩, ⟨48, true, (351423/1000000)⟩, ⟨37, true, (325149/1000000)⟩, ⟨249, true, (356689/500000)⟩, ⟨124, true, (29507/40000)⟩, ⟨367, true, (25451/250000)⟩, ⟨127, true, (8839/40000)⟩, ⟨579, true, (64711/500000)⟩, ⟨27, true, (32893/250000)⟩, ⟨17, true, (17417/100000)⟩, ⟨146, false, (613077/1000000)⟩, ⟨457, true, (1466/15625)⟩, ⟨378, true, (106259/1000000)⟩, ⟨127, false, (20601/50000)⟩, ⟨368, true, (96319/1000000)⟩, ⟨16, true, (180231/1000000)⟩, ⟨679, true, (102843/1000000)⟩, ⟨236, true, (129687/1000000)⟩, ⟨267, true, (20737/200000)⟩, ⟨247, true, (14859/40000)⟩, ⟨13, true, (184233/500000)⟩, ⟨248, true, (28127/200000)⟩, ⟨245, true, (19547/50000)⟩, ⟨157, true, (108981/1000000)⟩, ⟨279, true, (162859/1000000)⟩, ⟨149, true, (20123/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 33, 34, 36, 38, 41, 44, 45, 49, 50, 53, 56, 59, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 2, [78, 5, 17, 77, 52], ⟨269, true, (160217/1000000)⟩⟩, ⟨.polynomial 74, [19, 33, 79, 21, 9], ⟨126, true, (172503/1000000)⟩⟩, ⟨.polynomial 4, [12, 76, 81, 77, 57], ⟨138, true, (125411/1000000)⟩⟩, ⟨.polynomial 6, [91, 42, 84, 21, 62], ⟨129, true, (20707/200000)⟩⟩, ⟨.polynomial 7, [38, 69, 85, 77, 62], ⟨139, true, (65977/500000)⟩⟩, ⟨.polynomial 77, [38, 68, 43, 71, 32], ⟨479, true, (3769/31250)⟩⟩, ⟨.polynomial 9, [23, 71, 2, 73, 53], ⟨149, true, (20179/200000)⟩⟩, ⟨.polynomial 63, [43, 30, 76, 29, 25, 89, 56], ⟨47, true, (186467/1000000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (186467/1000000)⟩, ⟨149, true, (20179/200000)⟩, ⟨479, true, (3769/31250)⟩, ⟨139, true, (65977/500000)⟩, ⟨129, true, (20707/200000)⟩, ⟨138, true, (125411/1000000)⟩, ⟨126, true, (172503/1000000)⟩, ⟨269, true, (160217/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 75, [81, 88, 10, 92, 79, 20, 64], ⟨356, true, (6721/40000)⟩⟩, ⟨.polynomial 14, [80, 15, 37, 16, 6, 86, 63], ⟨168, true, (121231/1000000)⟩⟩, ⟨.polynomial 18, [46, 81, 87, 85, 88, 83, 63], ⟨456, true, (205177/1000000)⟩⟩, ⟨.polynomial 64, [29, 39, 14, 42, 46, 82, 57], ⟨346, true, (19609/125000)⟩⟩, ⟨.polynomial 20, [98, 78, 94, 87, 28, 81, 71], ⟨357, true, (18561/100000)⟩⟩, ⟨.polynomial 21, [95, 16, 24, 82, 25, 79, 72], ⟨578, true, (158417/1000000)⟩⟩, ⟨.polynomial 65, [46, 7, 44, 32, 13, 80, 38], ⟨279, true, (165111/1000000)⟩⟩, ⟨.polynomial 66, [104, 16, 29, 92, 15, 4, 65], ⟨56, true, (180211/1000000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (180211/1000000)⟩, ⟨279, true, (165111/1000000)⟩, ⟨578, true, (158417/1000000)⟩, ⟨357, true, (18561/100000)⟩, ⟨346, true, (19609/125000)⟩, ⟨456, true, (205177/1000000)⟩, ⟨168, true, (121231/1000000)⟩, ⟨356, true, (6721/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [105, 53, 34, 98, 104, 41, 75], ⟨257, true, (35769/250000)⟩⟩, ⟨.polynomial 67, [53, 80, 84, 37, 22, 83, 67], ⟨157, true, (110841/1000000)⟩⟩, ⟨.polynomial 26, [104, 81, 31, 88, 52, 39, 62], ⟨79, true, (155207/1000000)⟩⟩, ⟨.polynomial 28, [11, 42, 85], ⟨14, true, (453637/1000000)⟩⟩, ⟨.polynomial 78, [12, 1, 14], ⟨49, true, (231141/500000)⟩⟩, ⟨.polynomial 68, [103, 44, 3], ⟨15, true, (378011/1000000)⟩⟩, ⟨.polynomial 31, [53, 20, 93], ⟨123, true, (39519/100000)⟩⟩, ⟨.polynomial 32, [101, 100, 12], ⟨245, true, (391177/1000000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (391177/1000000)⟩, ⟨123, true, (39519/100000)⟩, ⟨15, true, (378011/1000000)⟩, ⟨49, true, (231141/500000)⟩, ⟨14, true, (453637/1000000)⟩, ⟨79, true, (155207/1000000)⟩, ⟨157, true, (110841/1000000)⟩, ⟨257, true, (35769/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [75, 102, 22], ⟨146, false, (38187/62500)⟩⟩, ⟨.polynomial 34, [8, 10, 46], ⟨259, true, (437609/1000000)⟩⟩, ⟨.polynomial 39, [8, 12, 90], ⟨158, true, (181129/500000)⟩⟩, ⟨.polynomial 40, [42, 89], ⟨248, true, (5679/40000)⟩⟩, ⟨.polynomial 70, [37, 36], ⟨234, true, (150871/1000000)⟩⟩, ⟨.polynomial 71, [7], ⟨13, true, (378011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [91, 18, 113, 115, 112, 17, 55], ⟨567, true, (103601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [91, 102, 60, 116, 46, 105, 34], ⟨468, true, (166699/1000000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (166699/1000000)⟩, ⟨567, true, (103601/1000000)⟩, ⟨13, true, (378011/1000000)⟩, ⟨234, true, (150871/1000000)⟩, ⟨248, true, (5679/40000)⟩, ⟨158, true, (181129/500000)⟩, ⟨259, true, (437609/1000000)⟩, ⟨146, false, (38187/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 103, 61, 117, 43, 58, 96], ⟨678, true, (133613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [91, 15, 56, 115, 122, 9, 51], ⟨247, true, (74647/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 16, 57, 116, 121, 111, 32], ⟨267, true, (52101/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [93, 17, 58, 117, 118, 24, 39], ⟨467, true, (163177/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [94, 18, 59, 118, 51, 104, 39], ⟨478, true, (34737/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [93, 27, 117, 66, 127, 14, 116], ⟨236, true, (65161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [91, 109, 36, 0, 44, 110, 11], ⟨568, true, (185053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [92, 110, 37, 1, 24, 109, 102], ⟨679, true, (103161/1000000)⟩⟩]
def state35 : List Endpoint := [⟨679, true, (103161/1000000)⟩, ⟨568, true, (185053/1000000)⟩, ⟨236, true, (65161/500000)⟩, ⟨478, true, (34737/200000)⟩, ⟨467, true, (163177/1000000)⟩, ⟨267, true, (52101/500000)⟩, ⟨247, true, (74647/200000)⟩, ⟨678, true, (133613/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨679, true, (103161/1000000)⟩, ⟨568, true, (185053/1000000)⟩, ⟨236, true, (65161/500000)⟩, ⟨478, true, (34737/200000)⟩, ⟨467, true, (163177/1000000)⟩, ⟨267, true, (52101/500000)⟩, ⟨247, true, (74647/200000)⟩, ⟨678, true, (133613/1000000)⟩, ⟨468, true, (166699/1000000)⟩, ⟨567, true, (103601/1000000)⟩, ⟨13, true, (378011/1000000)⟩, ⟨234, true, (150871/1000000)⟩, ⟨248, true, (5679/40000)⟩, ⟨259, true, (437609/1000000)⟩, ⟨146, false, (38187/62500)⟩, ⟨245, true, (391177/1000000)⟩, ⟨15, true, (378011/1000000)⟩, ⟨49, true, (231141/500000)⟩, ⟨14, true, (453637/1000000)⟩, ⟨157, true, (110841/1000000)⟩, ⟨257, true, (35769/250000)⟩, ⟨56, true, (180211/1000000)⟩, ⟨279, true, (165111/1000000)⟩, ⟨578, true, (158417/1000000)⟩, ⟨357, true, (18561/100000)⟩, ⟨456, true, (205177/1000000)⟩, ⟨356, true, (6721/40000)⟩, ⟨149, true, (20179/200000)⟩, ⟨479, true, (3769/31250)⟩, ⟨139, true, (65977/500000)⟩, ⟨129, true, (20707/200000)⟩, ⟨138, true, (125411/1000000)⟩, ⟨126, true, (172503/1000000)⟩, ⟨569, true, (335719/1000000)⟩, ⟨146, true, (23809/62500)⟩, ⟨247, false, (14063/25000)⟩, ⟨78, true, (355527/1000000)⟩, ⟨124, true, (29507/40000)⟩, ⟨367, true, (25451/250000)⟩, ⟨127, true, (8839/40000)⟩, ⟨27, true, (32893/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 41, 44, 48, 51, 58, 59, 60, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [41, 38, 5, 2, 30, 29, 64], ⟨169, true, (50849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [54, 26, 79, 80, 90, 19, 17], ⟨16, true, (183257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 36, 34, 81, 82, 77, 33], ⟨368, true, (48219/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 70, 42, 9, 55], ⟨127, false, (20513/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 71, 43, 10, 15, 80], ⟨347, true, (113857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 72, 44, 11, 85, 80, 36], ⟨378, true, (106801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [58, 73, 45, 12, 21, 76], ⟨457, true, (94097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 74, 46, 13, 20, 75, 73], ⟨579, true, (32391/250000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (32391/250000)⟩, ⟨457, true, (94097/1000000)⟩, ⟨378, true, (106801/1000000)⟩, ⟨347, true, (113857/500000)⟩, ⟨127, false, (20513/50000)⟩, ⟨368, true, (48219/500000)⟩, ⟨16, true, (183257/1000000)⟩, ⟨169, true, (50849/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [43, 12, 13, 87, 45, 47], ⟨126, true, (173181/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [58, 10, 86, 87, 49, 92, 45], ⟨67, true, (26279/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 38, 81, 5, 82, 44, 9], ⟨167, true, (128063/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 3, 82, 35, 21, 27, 93], ⟨17, true, (177241/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 1, 16, 79, 102, 101, 100], ⟨27, true, (26397/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 2, 17, 80, 81, 79, 46], ⟨579, true, (16243/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [56, 14, 42, 18, 51, 5, 44], ⟨127, true, (222897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 80, 38, 34, 41, 87, 12], ⟨367, true, (20411/200000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (20411/200000)⟩, ⟨127, true, (222897/1000000)⟩, ⟨579, true, (16243/125000)⟩, ⟨27, true, (26397/200000)⟩, ⟨17, true, (177241/1000000)⟩, ⟨167, true, (128063/1000000)⟩, ⟨67, true, (26279/200000)⟩, ⟨126, true, (173181/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [21, 5], ⟨124, true, (147823/200000)⟩⟩, ⟨.polynomial 43, [22, 17], ⟨249, true, (714213/1000000)⟩⟩, ⟨.polynomial 45, [104, 8, 2], ⟨37, true, (6529/20000)⟩⟩, ⟨.polynomial 46, [103, 100, 27], ⟨48, true, (352699/1000000)⟩⟩, ⟨.polynomial 48, [103, 8, 39], ⟨15, true, (190541/500000)⟩⟩, ⟨.polynomial 49, [42, 102, 22], ⟨58, true, (57283/125000)⟩⟩, ⟨.polynomial 50, [12, 103, 29], ⟨78, true, (44751/125000)⟩⟩, ⟨.polynomial 52, [25, 14, 95], ⟨123, true, (396503/1000000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (396503/1000000)⟩, ⟨78, true, (44751/125000)⟩, ⟨58, true, (57283/125000)⟩, ⟨15, true, (190541/500000)⟩, ⟨48, true, (352699/1000000)⟩, ⟨37, true, (6529/20000)⟩, ⟨249, true, (714213/1000000)⟩, ⟨124, true, (147823/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [26, 29, 8], ⟨237, true, (336579/1000000)⟩⟩, ⟨.polynomial 80, [77, 104, 16], ⟨146, false, (305157/500000)⟩⟩, ⟨.polynomial 54, [78, 11, 93], ⟨247, false, (280299/500000)⟩⟩, ⟨.polynomial 55, [47, 12, 46], ⟨125, true, (238407/500000)⟩⟩, ⟨.polynomial 56, [106, 105, 29], ⟨258, true, (371053/1000000)⟩⟩, ⟨.polynomial 57, [49, 51, 15], ⟨259, true, (438131/1000000)⟩⟩, ⟨.polynomial 72, [97, 34, 19], ⟨146, true, (4803/12500)⟩⟩, ⟨.polynomial 58, [98, 34, 96], ⟨148, true, (71937/200000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (71937/200000)⟩, ⟨146, true, (4803/12500)⟩, ⟨259, true, (438131/1000000)⟩, ⟨258, true, (371053/1000000)⟩, ⟨125, true, (238407/500000)⟩, ⟨247, false, (280299/500000)⟩, ⟨146, false, (305157/500000)⟩, ⟨237, true, (336579/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨148, true, (71937/200000)⟩, ⟨146, true, (4803/12500)⟩, ⟨259, true, (438131/1000000)⟩, ⟨258, true, (371053/1000000)⟩, ⟨125, true, (238407/500000)⟩, ⟨247, false, (280299/500000)⟩, ⟨146, false, (305157/500000)⟩, ⟨237, true, (336579/1000000)⟩, ⟨123, true, (396503/1000000)⟩, ⟨78, true, (44751/125000)⟩, ⟨58, true, (57283/125000)⟩, ⟨15, true, (190541/500000)⟩, ⟨48, true, (352699/1000000)⟩, ⟨37, true, (6529/20000)⟩, ⟨249, true, (714213/1000000)⟩, ⟨124, true, (147823/200000)⟩, ⟨367, true, (20411/200000)⟩, ⟨127, true, (222897/1000000)⟩, ⟨579, true, (16243/125000)⟩, ⟨27, true, (26397/200000)⟩, ⟨17, true, (177241/1000000)⟩, ⟨167, true, (128063/1000000)⟩, ⟨457, true, (94097/1000000)⟩, ⟨378, true, (106801/1000000)⟩, ⟨127, false, (20513/50000)⟩, ⟨368, true, (48219/500000)⟩, ⟨16, true, (183257/1000000)⟩, ⟨679, true, (103161/1000000)⟩, ⟨236, true, (65161/500000)⟩, ⟨267, true, (52101/500000)⟩, ⟨247, true, (74647/200000)⟩, ⟨567, true, (103601/1000000)⟩, ⟨13, true, (378011/1000000)⟩, ⟨248, true, (5679/40000)⟩, ⟨245, true, (391177/1000000)⟩, ⟨49, true, (231141/500000)⟩, ⟨157, true, (110841/1000000)⟩, ⟨279, true, (165111/1000000)⟩, ⟨149, true, (20179/200000)⟩, ⟨129, true, (20707/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 28, 29, 30, 32, 34, 37, 38, 41, 42, 44, 47, 49, 51, 54, 59, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 73, [36, 31, 21], ⟨156, true, (68501/200000)⟩⟩, ⟨.polynomial 59, [32, 19, 28], ⟨569, true, (168353/500000)⟩⟩, ⟨.polynomial 60, [91, 41, 90, 16, 53], ⟨29, true, (108737/1000000)⟩⟩, ⟨.polynomial 2, [81, 5, 17, 80, 55], ⟨269, true, (161089/1000000)⟩⟩, ⟨.polynomial 74, [19, 33, 82, 21, 9], ⟨126, true, (174361/1000000)⟩⟩, ⟨.polynomial 4, [13, 79, 84, 80, 60], ⟨138, true, (15741/125000)⟩⟩, ⟨.polynomial 6, [94, 44, 87, 21, 65], ⟨129, true, (103747/1000000)⟩⟩, ⟨.polynomial 7, [39, 72, 88, 80, 65], ⟨139, true, (133299/1000000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (133299/1000000)⟩, ⟨129, true, (103747/1000000)⟩, ⟨138, true, (15741/125000)⟩, ⟨126, true, (174361/1000000)⟩, ⟨269, true, (161089/1000000)⟩, ⟨29, true, (108737/1000000)⟩, ⟨569, true, (168353/500000)⟩, ⟨156, true, (68501/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 77, [38, 71, 45, 74, 32], ⟨479, true, (24407/200000)⟩⟩, ⟨.polynomial 9, [23, 74, 2, 76, 56], ⟨149, true, (3157/31250)⟩⟩, ⟨.polynomial 63, [44, 30, 79, 29, 25, 92, 59], ⟨47, true, (188207/1000000)⟩⟩, ⟨.polynomial 75, [84, 91, 10, 95, 82, 21, 67], ⟨356, true, (169049/1000000)⟩⟩, ⟨.polynomial 14, [83, 15, 37, 16, 6, 89, 66], ⟨168, true, (7653/62500)⟩⟩, ⟨.polynomial 18, [47, 84, 90, 88, 91, 86, 66], ⟨456, true, (20521/100000)⟩⟩, ⟨.polynomial 64, [29, 39, 14, 42, 47, 85, 60], ⟨346, true, (78947/500000)⟩⟩, ⟨.polynomial 20, [101, 81, 97, 90, 28, 84, 74], ⟨357, true, (5807/31250)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (5807/31250)⟩, ⟨346, true, (78947/500000)⟩, ⟨456, true, (20521/100000)⟩, ⟨168, true, (7653/62500)⟩, ⟨356, true, (169049/1000000)⟩, ⟨47, true, (188207/1000000)⟩, ⟨149, true, (3157/31250)⟩, ⟨479, true, (24407/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 21, [98, 16, 25, 85, 26, 82, 75], ⟨578, true, (2496/15625)⟩⟩, ⟨.polynomial 65, [46, 7, 44, 32, 13, 83, 23], ⟨279, true, (166727/1000000)⟩⟩, ⟨.polynomial 66, [107, 16, 53, 95, 15, 4, 68], ⟨56, true, (90843/500000)⟩⟩, ⟨.polynomial 23, [108, 55, 34, 101, 107, 41, 78], ⟨257, true, (143977/1000000)⟩⟩, ⟨.polynomial 67, [54, 83, 87, 37, 22, 86, 70], ⟨157, true, (111643/1000000)⟩⟩, ⟨.polynomial 26, [107, 84, 32, 91, 53, 39, 65], ⟨79, true, (39341/250000)⟩⟩, ⟨.polynomial 28, [11, 42, 88], ⟨14, true, (28653/62500)⟩⟩, ⟨.polynomial 78, [12, 1, 14], ⟨49, true, (233803/500000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (233803/500000)⟩, ⟨14, true, (28653/62500)⟩, ⟨79, true, (39341/250000)⟩, ⟨157, true, (111643/1000000)⟩, ⟨257, true, (143977/1000000)⟩, ⟨56, true, (90843/500000)⟩, ⟨279, true, (166727/1000000)⟩, ⟨578, true, (2496/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 68, [106, 44, 3], ⟨15, true, (95471/250000)⟩⟩, ⟨.polynomial 31, [53, 20, 96], ⟨123, true, (397683/1000000)⟩⟩, ⟨.polynomial 32, [104, 103, 12], ⟨245, true, (39121/100000)⟩⟩, ⟨.polynomial 79, [78, 105, 22], ⟨146, false, (304567/500000)⟩⟩, ⟨.polynomial 39, [7, 11, 92], ⟨158, true, (364387/1000000)⟩⟩, ⟨.polynomial 40, [41, 91], ⟨248, true, (14249/100000)⟩⟩, ⟨.polynomial 70, [37, 35], ⟨234, true, (30427/200000)⟩⟩, ⟨.polynomial 71, [6], ⟨13, true, (95471/250000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (95471/250000)⟩, ⟨234, true, (30427/200000)⟩, ⟨248, true, (14249/100000)⟩, ⟨158, true, (364387/1000000)⟩, ⟨146, false, (304567/500000)⟩, ⟨245, true, (39121/100000)⟩, ⟨123, true, (397683/1000000)⟩, ⟨15, true, (95471/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [93, 17, 115, 117, 114, 16, 54], ⟨567, true, (103657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [93, 104, 59, 118, 45, 107, 33], ⟨468, true, (167173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 105, 60, 119, 43, 57, 98], ⟨678, true, (67087/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [93, 14, 55, 117, 124, 8, 50], ⟨247, true, (373969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [94, 15, 56, 118, 123, 113, 31], ⟨267, true, (6529/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [95, 16, 57, 119, 120, 23, 38], ⟨467, true, (164173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [96, 17, 58, 120, 50, 106, 38], ⟨478, true, (174509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [95, 26, 119, 65, 129, 13, 118], ⟨236, true, (13063/100000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (13063/100000)⟩, ⟨478, true, (174509/1000000)⟩, ⟨467, true, (164173/1000000)⟩, ⟨267, true, (6529/62500)⟩, ⟨247, true, (373969/1000000)⟩, ⟨678, true, (67087/500000)⟩, ⟨468, true, (167173/1000000)⟩, ⟨567, true, (103657/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨236, true, (13063/100000)⟩, ⟨478, true, (174509/1000000)⟩, ⟨467, true, (164173/1000000)⟩, ⟨267, true, (6529/62500)⟩, ⟨247, true, (373969/1000000)⟩, ⟨678, true, (67087/500000)⟩, ⟨468, true, (167173/1000000)⟩, ⟨567, true, (103657/1000000)⟩, ⟨13, true, (95471/250000)⟩, ⟨234, true, (30427/200000)⟩, ⟨248, true, (14249/100000)⟩, ⟨158, true, (364387/1000000)⟩, ⟨146, false, (304567/500000)⟩, ⟨245, true, (39121/100000)⟩, ⟨15, true, (95471/250000)⟩, ⟨49, true, (233803/500000)⟩, ⟨14, true, (28653/62500)⟩, ⟨157, true, (111643/1000000)⟩, ⟨257, true, (143977/1000000)⟩, ⟨56, true, (90843/500000)⟩, ⟨279, true, (166727/1000000)⟩, ⟨578, true, (2496/15625)⟩, ⟨357, true, (5807/31250)⟩, ⟨456, true, (20521/100000)⟩, ⟨356, true, (169049/1000000)⟩, ⟨149, true, (3157/31250)⟩, ⟨479, true, (24407/200000)⟩, ⟨139, true, (133299/1000000)⟩, ⟨129, true, (103747/1000000)⟩, ⟨138, true, (15741/125000)⟩, ⟨126, true, (174361/1000000)⟩, ⟨569, true, (168353/500000)⟩, ⟨146, true, (4803/12500)⟩, ⟨258, true, (371053/1000000)⟩, ⟨247, false, (280299/500000)⟩, ⟨78, true, (44751/125000)⟩, ⟨124, true, (147823/200000)⟩, ⟨367, true, (20411/200000)⟩, ⟨127, true, (222897/1000000)⟩, ⟨579, true, (16243/125000)⟩, ⟨27, true, (26397/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 38, 41, 43, 45, 49, 55, 56, 57, 58, 59, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 72, 30, 0, 33, 73, 11], ⟨568, true, (37179/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 73, 31, 1, 21, 72, 65], ⟨679, true, (25847/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [43, 39, 5, 2, 30, 29, 66], ⟨169, true, (50997/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 26, 81, 82, 92, 19, 17], ⟨16, true, (18447/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 36, 34, 83, 84, 79, 33], ⟨368, true, (96493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [57, 72, 43, 9, 57], ⟨127, false, (204763/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 73, 44, 10, 15, 82], ⟨347, true, (45653/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 74, 45, 11, 87, 82, 36], ⟨378, true, (107049/1000000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (107049/1000000)⟩, ⟨347, true, (45653/200000)⟩, ⟨127, false, (204763/500000)⟩, ⟨368, true, (96493/1000000)⟩, ⟨16, true, (18447/100000)⟩, ⟨169, true, (50997/500000)⟩, ⟨679, true, (25847/250000)⟩, ⟨568, true, (37179/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [60, 75, 46, 12, 21, 78], ⟨457, true, (23551/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [43, 11, 12, 88, 45, 47], ⟨126, true, (87353/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [59, 9, 87, 88, 50, 93, 45], ⟨67, true, (4119/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 37, 82, 4, 83, 43, 8], ⟨167, true, (5141/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 51, 83, 34, 20, 26, 94], ⟨17, true, (44633/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 15, 80, 103, 102, 101], ⟨27, true, (26449/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 16, 81, 82, 80, 45], ⟨579, true, (4069/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [57, 13, 41, 17, 51, 5, 43], ⟨127, true, (223967/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (223967/1000000)⟩, ⟨579, true, (4069/31250)⟩, ⟨27, true, (26449/200000)⟩, ⟨17, true, (44633/250000)⟩, ⟨167, true, (5141/40000)⟩, ⟨67, true, (4119/31250)⟩, ⟨126, true, (87353/500000)⟩, ⟨457, true, (23551/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 81, 37, 33, 40, 88, 11], ⟨367, true, (102183/1000000)⟩⟩, ⟨.polynomial 42, [20, 5], ⟨124, true, (739839/1000000)⟩⟩, ⟨.polynomial 43, [21, 16], ⟨249, true, (357351/500000)⟩⟩, ⟨.polynomial 45, [105, 8, 2], ⟨37, true, (326991/1000000)⟩⟩, ⟨.polynomial 46, [104, 101, 26], ⟨48, true, (353173/1000000)⟩⟩, ⟨.polynomial 48, [104, 8, 38], ⟨15, true, (15327/40000)⟩⟩, ⟨.polynomial 49, [41, 103, 21], ⟨58, true, (460581/1000000)⟩⟩, ⟨.polynomial 50, [12, 104, 28], ⟨78, true, (179491/500000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (179491/500000)⟩, ⟨58, true, (460581/1000000)⟩, ⟨15, true, (15327/40000)⟩, ⟨48, true, (353173/1000000)⟩, ⟨37, true, (326991/1000000)⟩, ⟨249, true, (357351/500000)⟩, ⟨124, true, (739839/1000000)⟩, ⟨367, true, (102183/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [24, 14, 96], ⟨123, true, (6224/15625)⟩⟩, ⟨.polynomial 53, [25, 28, 8], ⟨237, true, (337277/1000000)⟩⟩, ⟨.polynomial 80, [78, 105, 16], ⟨146, false, (608789/1000000)⟩⟩, ⟨.polynomial 54, [79, 11, 94], ⟨247, false, (69941/125000)⟩⟩, ⟨.polynomial 55, [46, 12, 45], ⟨125, true, (479587/1000000)⟩⟩, ⟨.polynomial 56, [107, 106, 28], ⟨258, true, (74379/200000)⟩⟩, ⟨.polynomial 57, [48, 50, 15], ⟨259, true, (27557/62500)⟩⟩, ⟨.polynomial 72, [98, 33, 19], ⟨146, true, (192849/500000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (192849/500000)⟩, ⟨259, true, (27557/62500)⟩, ⟨258, true, (74379/200000)⟩, ⟨125, true, (479587/1000000)⟩, ⟨247, false, (69941/125000)⟩, ⟨146, false, (608789/1000000)⟩, ⟨237, true, (337277/1000000)⟩, ⟨123, true, (6224/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨146, true, (192849/500000)⟩, ⟨259, true, (27557/62500)⟩, ⟨258, true, (74379/200000)⟩, ⟨125, true, (479587/1000000)⟩, ⟨247, false, (69941/125000)⟩, ⟨146, false, (608789/1000000)⟩, ⟨237, true, (337277/1000000)⟩, ⟨123, true, (6224/15625)⟩, ⟨78, true, (179491/500000)⟩, ⟨58, true, (460581/1000000)⟩, ⟨15, true, (15327/40000)⟩, ⟨48, true, (353173/1000000)⟩, ⟨37, true, (326991/1000000)⟩, ⟨249, true, (357351/500000)⟩, ⟨124, true, (739839/1000000)⟩, ⟨367, true, (102183/1000000)⟩, ⟨127, true, (223967/1000000)⟩, ⟨579, true, (4069/31250)⟩, ⟨27, true, (26449/200000)⟩, ⟨17, true, (44633/250000)⟩, ⟨167, true, (5141/40000)⟩, ⟨457, true, (23551/250000)⟩, ⟨378, true, (107049/1000000)⟩, ⟨127, false, (204763/500000)⟩, ⟨368, true, (96493/1000000)⟩, ⟨16, true, (18447/100000)⟩, ⟨679, true, (25847/250000)⟩, ⟨236, true, (13063/100000)⟩, ⟨478, true, (174509/1000000)⟩, ⟨267, true, (6529/62500)⟩, ⟨247, true, (373969/1000000)⟩, ⟨567, true, (103657/1000000)⟩, ⟨13, true, (95471/250000)⟩, ⟨248, true, (14249/100000)⟩, ⟨245, true, (39121/100000)⟩, ⟨49, true, (233803/500000)⟩, ⟨157, true, (111643/1000000)⟩, ⟨279, true, (166727/1000000)⟩, ⟨149, true, (3157/31250)⟩, ⟨129, true, (103747/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42, 45, 47, 49, 52, 57, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 58, [66, 28, 64], ⟨148, true, (360509/1000000)⟩⟩, ⟨.polynomial 73, [37, 32, 21], ⟨156, true, (13753/40000)⟩⟩, ⟨.polynomial 59, [33, 19, 28], ⟨569, true, (337253/1000000)⟩⟩, ⟨.polynomial 60, [91, 42, 90, 16, 54], ⟨29, true, (108857/1000000)⟩⟩, ⟨.polynomial 2, [81, 5, 17, 80, 56], ⟨269, true, (80773/500000)⟩⟩, ⟨.polynomial 74, [19, 34, 82, 21, 9], ⟨126, true, (175353/1000000)⟩⟩, ⟨.polynomial 4, [13, 79, 84, 80, 61], ⟨138, true, (63093/500000)⟩⟩, ⟨.polynomial 81, [41, 45, 21, 74, 57], ⟨145, true, (12359/100000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (12359/100000)⟩, ⟨138, true, (63093/500000)⟩, ⟨126, true, (175353/1000000)⟩, ⟨269, true, (80773/500000)⟩, ⟨29, true, (108857/1000000)⟩, ⟨569, true, (337253/1000000)⟩, ⟨156, true, (13753/40000)⟩, ⟨148, true, (360509/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [95, 46, 88, 22, 67], ⟨129, true, (103853/1000000)⟩⟩, ⟨.polynomial 7, [41, 74, 89, 81, 67], ⟨139, true, (33461/250000)⟩⟩, ⟨.polynomial 77, [40, 73, 47, 76, 33], ⟨479, true, (122787/1000000)⟩⟩, ⟨.polynomial 9, [24, 76, 2, 78, 58], ⟨149, true, (50549/500000)⟩⟩, ⟨.polynomial 10, [75, 97, 81, 22, 2, 93, 69], ⟨137, true, (38429/250000)⟩⟩, ⟨.polynomial 63, [47, 32, 5, 31, 27, 94, 62], ⟨47, true, (37793/200000)⟩⟩, ⟨.polynomial 75, [86, 93, 12, 97, 84, 23, 70], ⟨356, true, (169499/1000000)⟩⟩, ⟨.polynomial 14, [85, 17, 39, 18, 8, 91, 69], ⟨168, true, (61487/500000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (61487/500000)⟩, ⟨356, true, (169499/1000000)⟩, ⟨47, true, (37793/200000)⟩, ⟨137, true, (38429/250000)⟩, ⟨149, true, (50549/500000)⟩, ⟨479, true, (122787/1000000)⟩, ⟨139, true, (33461/250000)⟩, ⟨129, true, (103853/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 18, [50, 86, 92, 90, 93, 88, 69], ⟨456, true, (41043/200000)⟩⟩, ⟨.polynomial 64, [31, 41, 16, 44, 50, 87, 63], ⟨346, true, (158347/1000000)⟩⟩, ⟨.polynomial 20, [103, 84, 99, 92, 30, 10, 77], ⟨357, true, (185949/1000000)⟩⟩, ⟨.polynomial 21, [100, 18, 27, 11, 28, 85, 78], ⟨578, true, (160331/1000000)⟩⟩, ⟨.polynomial 65, [49, 8, 46, 34, 15, 86, 25], ⟨279, true, (167669/1000000)⟩⟩, ⟨.polynomial 66, [109, 18, 56, 97, 17, 4, 71], ⟨56, true, (91227/500000)⟩⟩, ⟨.polynomial 23, [110, 58, 36, 103, 109, 43, 81], ⟨257, true, (144377/1000000)⟩⟩, ⟨.polynomial 67, [57, 86, 90, 39, 24, 89, 73], ⟨157, true, (22411/200000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (22411/200000)⟩, ⟨257, true, (144377/1000000)⟩, ⟨56, true, (91227/500000)⟩, ⟨279, true, (167669/1000000)⟩, ⟨578, true, (160331/1000000)⟩, ⟨357, true, (185949/1000000)⟩, ⟨346, true, (158347/1000000)⟩, ⟨456, true, (41043/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 26, [109, 87, 34, 93, 56, 41, 68], ⟨79, true, (39569/250000)⟩⟩, ⟨.polynomial 28, [11, 44, 91], ⟨14, true, (460497/1000000)⟩⟩, ⟨.polynomial 78, [12, 1, 15], ⟨49, true, (117507/250000)⟩⟩, ⟨.polynomial 68, [108, 46, 3], ⟨15, true, (383587/1000000)⟩⟩, ⟨.polynomial 31, [55, 22, 98], ⟨123, true, (398983/1000000)⟩⟩, ⟨.polynomial 32, [106, 105, 12], ⟨245, true, (78243/200000)⟩⟩, ⟨.polynomial 79, [81, 107, 24], ⟨146, false, (304071/500000)⟩⟩, ⟨.polynomial 39, [7, 11, 95], ⟨158, true, (182693/500000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (182693/500000)⟩, ⟨146, false, (304071/500000)⟩, ⟨245, true, (78243/200000)⟩, ⟨123, true, (398983/1000000)⟩, ⟨15, true, (383587/1000000)⟩, ⟨49, true, (117507/250000)⟩, ⟨14, true, (460497/1000000)⟩, ⟨79, true, (39569/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [43, 94], ⟨248, true, (71341/500000)⟩⟩, ⟨.polynomial 70, [39, 37], ⟨234, true, (152803/1000000)⟩⟩, ⟨.polynomial 71, [6], ⟨13, true, (383587/1000000)⟩⟩, ⟨.polynomial 82, [27], ⟨134, false, (87641/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [97, 18, 118, 120, 117, 17, 57], ⟨567, true, (103683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [97, 107, 62, 121, 48, 110, 36], ⟨468, true, (41839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 108, 63, 122, 46, 60, 102], ⟨678, true, (67203/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [97, 15, 58, 120, 127, 9, 53], ⟨247, true, (93573/250000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (93573/250000)⟩, ⟨678, true, (67203/500000)⟩, ⟨468, true, (41839/250000)⟩, ⟨567, true, (103683/1000000)⟩, ⟨134, false, (87641/100000)⟩, ⟨13, true, (383587/1000000)⟩, ⟨234, true, (152803/1000000)⟩, ⟨248, true, (71341/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨247, true, (93573/250000)⟩, ⟨678, true, (67203/500000)⟩, ⟨468, true, (41839/250000)⟩, ⟨567, true, (103683/1000000)⟩, ⟨134, false, (87641/100000)⟩, ⟨13, true, (383587/1000000)⟩, ⟨234, true, (152803/1000000)⟩, ⟨248, true, (71341/500000)⟩, ⟨158, true, (182693/500000)⟩, ⟨146, false, (304071/500000)⟩, ⟨245, true, (78243/200000)⟩, ⟨123, true, (398983/1000000)⟩, ⟨15, true, (383587/1000000)⟩, ⟨49, true, (117507/250000)⟩, ⟨14, true, (460497/1000000)⟩, ⟨157, true, (22411/200000)⟩, ⟨257, true, (144377/1000000)⟩, ⟨56, true, (91227/500000)⟩, ⟨279, true, (167669/1000000)⟩, ⟨578, true, (160331/1000000)⟩, ⟨357, true, (185949/1000000)⟩, ⟨456, true, (41043/200000)⟩, ⟨168, true, (61487/500000)⟩, ⟨356, true, (169499/1000000)⟩, ⟨137, true, (38429/250000)⟩, ⟨149, true, (50549/500000)⟩, ⟨479, true, (122787/1000000)⟩, ⟨139, true, (33461/250000)⟩, ⟨129, true, (103853/1000000)⟩, ⟨138, true, (63093/500000)⟩, ⟨126, true, (175353/1000000)⟩, ⟨569, true, (337253/1000000)⟩, ⟨148, true, (360509/1000000)⟩, ⟨146, true, (192849/500000)⟩, ⟨258, true, (74379/200000)⟩, ⟨247, false, (69941/125000)⟩, ⟨78, true, (179491/500000)⟩, ⟨48, true, (353173/1000000)⟩, ⟨124, true, (739839/1000000)⟩, ⟨367, true, (102183/1000000)⟩, ⟨127, true, (223967/1000000)⟩, ⟨579, true, (4069/31250)⟩, ⟨27, true, (26449/200000)⟩, ⟨17, true, (44633/250000)⟩, ⟨16, true, (18447/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 37, 39, 40, 42, 44, 48, 51, 54, 55, 56, 57, 58, 59, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 15, 43, 86, 91, 81, 30], ⟨267, true, (26151/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 16, 44, 87, 88, 22, 34], ⟨467, true, (164599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 17, 45, 88, 39, 75, 34], ⟨478, true, (43717/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 25, 87, 47, 97, 14, 86], ⟨236, true, (130791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [62, 79, 34, 0, 38, 80, 12], ⟨568, true, (93139/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 80, 35, 1, 23, 79, 73], ⟨679, true, (103521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [51, 45, 5, 2, 34, 33, 74], ⟨169, true, (102121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 28, 88, 89, 99, 21, 19], ⟨16, true, (36999/200000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (36999/200000)⟩, ⟨169, true, (102121/1000000)⟩, ⟨679, true, (103521/1000000)⟩, ⟨568, true, (93139/500000)⟩, ⟨236, true, (130791/1000000)⟩, ⟨478, true, (43717/250000)⟩, ⟨467, true, (164599/1000000)⟩, ⟨267, true, (26151/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 41, 38, 90, 91, 86, 37], ⟨368, true, (96521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 80, 49, 9, 65], ⟨127, false, (409203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [66, 81, 50, 10, 16, 89], ⟨347, true, (228519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 82, 51, 11, 94, 89, 40], ⟨378, true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [47, 10, 11, 94, 50, 52], ⟨126, true, (175539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [68, 39, 31, 13, 23, 85], ⟨457, true, (47259/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [67, 9, 94, 95, 56, 100, 50], ⟨67, true, (32999/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [19, 86, 39, 4, 75, 73], ⟨237, false, (117991/200000)⟩⟩]
def state55 : List Endpoint := [⟨237, false, (117991/200000)⟩, ⟨67, true, (32999/250000)⟩, ⟨457, true, (47259/500000)⟩, ⟨126, true, (175539/1000000)⟩, ⟨378, true, (107171/1000000)⟩, ⟨347, true, (228519/1000000)⟩, ⟨127, false, (409203/1000000)⟩, ⟨368, true, (96521/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 42, 90, 5, 91, 49, 9], ⟨167, true, (16091/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [65, 58, 91, 37, 22, 29, 102], ⟨17, true, (89569/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 1, 16, 89, 111, 110, 109], ⟨27, true, (132371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 2, 17, 90, 91, 89, 50], ⟨579, true, (8147/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [66, 14, 46, 18, 58, 7, 48], ⟨127, true, (7017/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 90, 40, 36, 44, 96, 12], ⟨367, true, (639/6250)⟩⟩, ⟨.polynomial 42, [21, 5], ⟨124, true, (370091/500000)⟩⟩, ⟨.polynomial 43, [22, 17], ⟨249, true, (28599/40000)⟩⟩]
def state56 : List Endpoint := [⟨249, true, (28599/40000)⟩, ⟨124, true, (370091/500000)⟩, ⟨367, true, (639/6250)⟩, ⟨127, true, (7017/31250)⟩, ⟨579, true, (8147/62500)⟩, ⟨27, true, (132371/1000000)⟩, ⟨17, true, (89569/500000)⟩, ⟨167, true, (16091/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨249, true, (28599/40000)⟩, ⟨124, true, (370091/500000)⟩, ⟨367, true, (639/6250)⟩, ⟨127, true, (7017/31250)⟩, ⟨579, true, (8147/62500)⟩, ⟨27, true, (132371/1000000)⟩, ⟨17, true, (89569/500000)⟩, ⟨167, true, (16091/125000)⟩, ⟨237, false, (117991/200000)⟩, ⟨67, true, (32999/250000)⟩, ⟨457, true, (47259/500000)⟩, ⟨126, true, (175539/1000000)⟩, ⟨378, true, (107171/1000000)⟩, ⟨127, false, (409203/1000000)⟩, ⟨368, true, (96521/1000000)⟩, ⟨16, true, (36999/200000)⟩, ⟨679, true, (103521/1000000)⟩, ⟨568, true, (93139/500000)⟩, ⟨236, true, (130791/1000000)⟩, ⟨478, true, (43717/250000)⟩, ⟨467, true, (164599/1000000)⟩, ⟨267, true, (26151/250000)⟩, ⟨247, true, (93573/250000)⟩, ⟨678, true, (67203/500000)⟩, ⟨468, true, (41839/250000)⟩, ⟨567, true, (103683/1000000)⟩, ⟨13, true, (383587/1000000)⟩, ⟨248, true, (71341/500000)⟩, ⟨245, true, (78243/200000)⟩, ⟨49, true, (117507/250000)⟩, ⟨157, true, (22411/200000)⟩, ⟨257, true, (144377/1000000)⟩, ⟨56, true, (91227/500000)⟩, ⟨279, true, (167669/1000000)⟩, ⟨149, true, (50549/500000)⟩, ⟨129, true, (103853/1000000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 37, 39, 40, 41, 42, 49, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [79, 9, 2], ⟨37, true, (81809/250000)⟩⟩, ⟨.polynomial 46, [78, 75, 25], ⟨48, true, (88339/250000)⟩⟩, ⟨.polynomial 48, [78, 8, 32], ⟨15, true, (384193/1000000)⟩⟩, ⟨.polynomial 49, [35, 77, 20], ⟨58, true, (115433/250000)⟩⟩, ⟨.polynomial 50, [13, 78, 27], ⟨78, true, (179701/500000)⟩⟩, ⟨.polynomial 52, [23, 16, 70], ⟨123, true, (39933/100000)⟩⟩, ⟨.polynomial 53, [24, 27, 8], ⟨237, true, (67527/200000)⟩⟩, ⟨.polynomial 80, [53, 79, 18], ⟨146, false, (151989/250000)⟩⟩]
def state57 : List Endpoint := [⟨146, false, (151989/250000)⟩, ⟨237, true, (67527/200000)⟩, ⟨123, true, (39933/100000)⟩, ⟨78, true, (179701/500000)⟩, ⟨58, true, (115433/250000)⟩, ⟨15, true, (384193/1000000)⟩, ⟨48, true, (88339/250000)⟩, ⟨37, true, (81809/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 54, [54, 11, 69], ⟨247, false, (558951/1000000)⟩⟩, ⟨.polynomial 55, [40, 12, 39], ⟨125, true, (30061/62500)⟩⟩, ⟨.polynomial 56, [81, 80, 27], ⟨258, true, (186139/500000)⟩⟩, ⟨.polynomial 57, [42, 44, 15], ⟨259, true, (221199/500000)⟩⟩, ⟨.polynomial 72, [73, 32, 19], ⟨146, true, (386327/1000000)⟩⟩, ⟨.polynomial 58, [74, 32, 72], ⟨148, true, (90217/250000)⟩⟩, ⟨.polynomial 73, [44, 39, 21], ⟨156, true, (172233/500000)⟩⟩, ⟨.polynomial 59, [40, 19, 31], ⟨569, true, (84389/250000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (84389/250000)⟩, ⟨156, true, (172233/500000)⟩, ⟨148, true, (90217/250000)⟩, ⟨146, true, (386327/1000000)⟩, ⟨259, true, (221199/500000)⟩, ⟨258, true, (186139/500000)⟩, ⟨125, true, (30061/62500)⟩, ⟨247, false, (558951/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [99, 51, 98, 16, 62], ⟨29, true, (108919/1000000)⟩⟩, ⟨.polynomial 2, [89, 5, 17, 88, 64], ⟨269, true, (2528/15625)⟩⟩, ⟨.polynomial 74, [19, 39, 90, 21, 9], ⟨126, true, (4397/25000)⟩⟩, ⟨.polynomial 4, [13, 87, 92, 88, 69], ⟨138, true, (63163/500000)⟩⟩, ⟨.polynomial 81, [48, 54, 21, 82, 65], ⟨145, true, (6183/50000)⟩⟩, ⟨.polynomial 6, [103, 55, 96, 22, 75], ⟨129, true, (3247/31250)⟩⟩, ⟨.polynomial 7, [48, 82, 97, 89, 75], ⟨139, true, (33521/250000)⟩⟩, ⟨.polynomial 77, [45, 81, 56, 84, 36], ⟨479, true, (30793/250000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (30793/250000)⟩, ⟨139, true, (33521/250000)⟩, ⟨129, true, (3247/31250)⟩, ⟨145, true, (6183/50000)⟩, ⟨138, true, (63163/500000)⟩, ⟨126, true, (4397/25000)⟩, ⟨269, true, (2528/15625)⟩, ⟨29, true, (108919/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 9, [24, 84, 2, 86, 66], ⟨149, true, (50569/500000)⟩⟩, ⟨.polynomial 10, [83, 105, 89, 22, 2, 101, 77], ⟨137, true, (153893/1000000)⟩⟩, ⟨.polynomial 63, [54, 32, 5, 31, 27, 102, 70], ⟨47, true, (47331/250000)⟩⟩, ⟨.polynomial 75, [94, 101, 12, 105, 92, 23, 78], ⟨356, true, (4243/25000)⟩⟩, ⟨.polynomial 14, [93, 17, 42, 18, 8, 99, 77], ⟨168, true, (61617/500000)⟩⟩, ⟨.polynomial 18, [57, 94, 100, 98, 101, 96, 77], ⟨456, true, (6413/31250)⟩⟩, ⟨.polynomial 64, [31, 44, 16, 48, 57, 95, 71], ⟨346, true, (158559/1000000)⟩⟩, ⟨.polynomial 20, [111, 92, 107, 100, 30, 10, 85], ⟨357, true, (9301/50000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (9301/50000)⟩, ⟨346, true, (158559/1000000)⟩, ⟨456, true, (6413/31250)⟩, ⟨168, true, (61617/500000)⟩, ⟨356, true, (4243/25000)⟩, ⟨47, true, (47331/250000)⟩, ⟨137, true, (153893/1000000)⟩, ⟨149, true, (50569/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 21, [108, 18, 27, 11, 28, 93, 86], ⟨578, true, (8031/50000)⟩⟩, ⟨.polynomial 65, [54, 8, 49, 34, 15, 94, 25], ⟨279, true, (168187/1000000)⟩⟩, ⟨.polynomial 66, [117, 18, 63, 105, 17, 4, 79], ⟨56, true, (91411/500000)⟩⟩, ⟨.polynomial 23, [118, 65, 36, 111, 117, 45, 89], ⟨257, true, (144611/1000000)⟩⟩, ⟨.polynomial 67, [64, 94, 98, 39, 24, 97, 81], ⟨157, true, (4491/40000)⟩⟩, ⟨.polynomial 26, [117, 95, 34, 101, 63, 41, 76], ⟨79, true, (1587/10000)⟩⟩, ⟨.polynomial 28, [11, 44, 99], ⟨14, true, (230731/500000)⟩⟩, ⟨.polynomial 78, [12, 1, 15], ⟨49, true, (117799/250000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (117799/250000)⟩, ⟨14, true, (230731/500000)⟩, ⟨79, true, (1587/10000)⟩, ⟨157, true, (4491/40000)⟩, ⟨257, true, (144611/1000000)⟩, ⟨56, true, (91411/500000)⟩, ⟨279, true, (168187/1000000)⟩, ⟨578, true, (8031/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨49, true, (117799/250000)⟩, ⟨14, true, (230731/500000)⟩, ⟨157, true, (4491/40000)⟩, ⟨257, true, (144611/1000000)⟩, ⟨56, true, (91411/500000)⟩, ⟨279, true, (168187/1000000)⟩, ⟨578, true, (8031/50000)⟩, ⟨357, true, (9301/50000)⟩, ⟨346, true, (158559/1000000)⟩, ⟨456, true, (6413/31250)⟩, ⟨168, true, (61617/500000)⟩, ⟨356, true, (4243/25000)⟩, ⟨137, true, (153893/1000000)⟩, ⟨149, true, (50569/500000)⟩, ⟨479, true, (30793/250000)⟩, ⟨139, true, (33521/250000)⟩, ⟨129, true, (3247/31250)⟩, ⟨145, true, (6183/50000)⟩, ⟨138, true, (63163/500000)⟩, ⟨126, true, (4397/25000)⟩, ⟨569, true, (84389/250000)⟩, ⟨148, true, (90217/250000)⟩, ⟨146, true, (386327/1000000)⟩, ⟨258, true, (186139/500000)⟩, ⟨247, false, (558951/1000000)⟩, ⟨237, true, (67527/200000)⟩, ⟨78, true, (179701/500000)⟩, ⟨48, true, (88339/250000)⟩, ⟨124, true, (370091/500000)⟩, ⟨367, true, (639/6250)⟩, ⟨127, true, (7017/31250)⟩, ⟨579, true, (8147/62500)⟩, ⟨27, true, (132371/1000000)⟩, ⟨17, true, (89569/500000)⟩, ⟨237, false, (117991/200000)⟩, ⟨457, true, (47259/500000)⟩, ⟨378, true, (107171/1000000)⟩, ⟨16, true, (36999/200000)⟩, ⟨236, true, (130791/1000000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨24, false, (7651828597143/12550000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 29, 31, 33, 35, 38, 41, 42, 43, 44, 45, 46, 48, 50, 52, 55, 58, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 68, [78, 33, 2], ⟨15, true, (384413/1000000)⟩⟩, ⟨.polynomial 31, [39, 20, 68], ⟨123, true, (399671/1000000)⟩⟩, ⟨.polynomial 32, [76, 75, 11], ⟨245, true, (24451/62500)⟩⟩, ⟨.polynomial 79, [51, 77, 22], ⟨146, false, (121523/200000)⟩⟩, ⟨.polynomial 39, [6, 10, 65], ⟨158, true, (73179/200000)⟩⟩, ⟨.polynomial 40, [32, 64], ⟨248, true, (35689/250000)⟩⟩, ⟨.polynomial 70, [31, 30], ⟨234, true, (38289/250000)⟩⟩, ⟨.polynomial 71, [6], ⟨13, true, (384413/1000000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (384413/1000000)⟩, ⟨234, true, (38289/250000)⟩, ⟨248, true, (35689/250000)⟩, ⟨158, true, (73179/200000)⟩, ⟨146, false, (121523/200000)⟩, ⟨245, true, (24451/62500)⟩, ⟨123, true, (399671/1000000)⟩, ⟨15, true, (384413/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 82, [25], ⟨134, false, (43817/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 17, 88, 90, 87, 16, 44], ⟨567, true, (103727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 77, 47, 91, 37, 80, 31], ⟨468, true, (20929/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 78, 48, 92, 37, 47, 72], ⟨678, true, (134511/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 14, 45, 90, 97, 9, 40], ⟨247, true, (93611/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 15, 46, 91, 96, 86, 32], ⟨267, true, (52339/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 16, 47, 92, 93, 23, 36], ⟨467, true, (164791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 17, 48, 93, 42, 80, 36], ⟨478, true, (43759/250000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (43759/250000)⟩, ⟨467, true, (164791/1000000)⟩, ⟨267, true, (52339/500000)⟩, ⟨247, true, (93611/250000)⟩, ⟨678, true, (134511/1000000)⟩, ⟨468, true, (20929/125000)⟩, ⟨567, true, (103727/1000000)⟩, ⟨134, false, (43817/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 26, 92, 53, 102, 14, 91], ⟨236, true, (32719/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [67, 84, 36, 0, 40, 85, 12], ⟨568, true, (46617/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 85, 37, 1, 23, 84, 78], ⟨679, true, (51797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [53, 48, 5, 2, 35, 34, 79], ⟨169, true, (102179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 29, 93, 94, 104, 21, 19], ⟨16, true, (37049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 43, 40, 95, 96, 91, 39], ⟨368, true, (12067/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 85, 52, 9, 70], ⟨127, false, (409051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 86, 53, 10, 16, 94], ⟨347, true, (228643/1000000)⟩⟩]
def state64 : List Endpoint := [⟨347, true, (228643/1000000)⟩, ⟨127, false, (409051/1000000)⟩, ⟨368, true, (12067/125000)⟩, ⟨16, true, (37049/200000)⟩, ⟨169, true, (102179/1000000)⟩, ⟨679, true, (51797/500000)⟩, ⟨568, true, (46617/250000)⟩, ⟨236, true, (32719/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 87, 54, 11, 99, 94, 42], ⟨378, true, (107237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [49, 10, 11, 99, 53, 55], ⟨126, true, (87989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [73, 40, 31, 13, 23, 90], ⟨457, true, (94707/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [72, 9, 99, 100, 59, 105, 53], ⟨67, true, (132081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [19, 91, 40, 4, 80, 78], ⟨237, false, (11799/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 43, 95, 5, 96, 51, 9], ⟨167, true, (128817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 61, 96, 37, 22, 29, 107], ⟨17, true, (179439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 1, 16, 94, 116, 115, 114], ⟨27, true, (8277/62500)⟩⟩]
def state65 : List Endpoint := [⟨27, true, (8277/62500)⟩, ⟨17, true, (179439/1000000)⟩, ⟨167, true, (128817/1000000)⟩, ⟨237, false, (11799/20000)⟩, ⟨67, true, (132081/1000000)⟩, ⟨457, true, (94707/1000000)⟩, ⟨126, true, (87989/500000)⟩, ⟨378, true, (107237/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨27, true, (8277/62500)⟩, ⟨17, true, (179439/1000000)⟩, ⟨167, true, (128817/1000000)⟩, ⟨237, false, (11799/20000)⟩, ⟨67, true, (132081/1000000)⟩, ⟨457, true, (94707/1000000)⟩, ⟨126, true, (87989/500000)⟩, ⟨378, true, (107237/1000000)⟩, ⟨127, false, (409051/1000000)⟩, ⟨368, true, (12067/125000)⟩, ⟨16, true, (37049/200000)⟩, ⟨679, true, (51797/500000)⟩, ⟨568, true, (46617/250000)⟩, ⟨236, true, (32719/250000)⟩, ⟨478, true, (43759/250000)⟩, ⟨467, true, (164791/1000000)⟩, ⟨267, true, (52339/500000)⟩, ⟨247, true, (93611/250000)⟩, ⟨678, true, (134511/1000000)⟩, ⟨468, true, (20929/125000)⟩, ⟨567, true, (103727/1000000)⟩, ⟨13, true, (384413/1000000)⟩, ⟨248, true, (35689/250000)⟩, ⟨146, false, (121523/200000)⟩, ⟨245, true, (24451/62500)⟩, ⟨49, true, (117799/250000)⟩, ⟨157, true, (4491/40000)⟩, ⟨257, true, (144611/1000000)⟩, ⟨56, true, (91411/500000)⟩, ⟨279, true, (168187/1000000)⟩, ⟨578, true, (8031/50000)⟩, ⟨456, true, (6413/31250)⟩, ⟨356, true, (4243/25000)⟩, ⟨149, true, (50569/500000)⟩, ⟨479, true, (30793/250000)⟩, ⟨129, true, (3247/31250)⟩, ⟨569, true, (84389/250000)⟩, ⟨124, true, (370091/500000)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨128, false, (52412513861/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 32, 34, 35, 36, 37, 38, 41, 43, 45, 46, 48, 52, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 2, 15, 61, 62, 60, 36], ⟨579, true, (130431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [39, 12, 35, 16, 38, 7, 36], ⟨127, true, (224841/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 61, 32, 28, 34, 67, 11], ⟨367, true, (25567/250000)⟩⟩, ⟨.polynomial 42, [19, 5], ⟨124, true, (148069/200000)⟩⟩, ⟨.polynomial 43, [20, 15], ⟨249, true, (357561/500000)⟩⟩, ⟨.polynomial 45, [84, 9, 2], ⟨37, true, (327349/1000000)⟩⟩, ⟨.polynomial 46, [83, 80, 25], ⟨48, true, (44179/125000)⟩⟩, ⟨.polynomial 48, [83, 8, 33], ⟨15, true, (192357/500000)⟩⟩]
def state66 : List Endpoint := [⟨15, true, (192357/500000)⟩, ⟨48, true, (44179/125000)⟩, ⟨37, true, (327349/1000000)⟩, ⟨249, true, (357561/500000)⟩, ⟨124, true, (148069/200000)⟩, ⟨367, true, (25567/250000)⟩, ⟨127, true, (224841/1000000)⟩, ⟨579, true, (130431/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 49, [36, 82, 20], ⟨58, true, (46229/100000)⟩⟩, ⟨.polynomial 50, [13, 83, 27], ⟨78, true, (44949/125000)⟩⟩, ⟨.polynomial 52, [23, 16, 75], ⟨123, true, (199927/500000)⟩⟩, ⟨.polynomial 53, [24, 27, 8], ⟨237, true, (168911/500000)⟩⟩, ⟨.polynomial 80, [59, 84, 18], ⟨146, false, (607517/1000000)⟩⟩, ⟨.polynomial 54, [60, 11, 74], ⟨247, false, (279327/500000)⟩⟩, ⟨.polynomial 55, [41, 12, 40], ⟨125, true, (481727/1000000)⟩⟩, ⟨.polynomial 56, [86, 85, 27], ⟨258, true, (93117/250000)⟩⟩]
def state67 : List Endpoint := [⟨258, true, (93117/250000)⟩, ⟨125, true, (481727/1000000)⟩, ⟨247, false, (279327/500000)⟩, ⟨146, false, (607517/1000000)⟩, ⟨237, true, (168911/500000)⟩, ⟨123, true, (199927/500000)⟩, ⟨78, true, (44949/125000)⟩, ⟨58, true, (46229/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 57, [43, 45, 15], ⟨259, true, (443229/1000000)⟩⟩, ⟨.polynomial 72, [78, 32, 19], ⟨146, true, (24163/62500)⟩⟩, ⟨.polynomial 58, [79, 32, 77], ⟨148, true, (90259/250000)⟩⟩, ⟨.polynomial 73, [45, 39, 21], ⟨156, true, (344819/1000000)⟩⟩, ⟨.polynomial 59, [40, 19, 31], ⟨569, true, (42219/125000)⟩⟩, ⟨.polynomial 60, [104, 56, 103, 16, 68], ⟨29, true, (108951/1000000)⟩⟩, ⟨.polynomial 74, [18, 38, 94, 20, 8], ⟨126, true, (22019/125000)⟩⟩, ⟨.polynomial 83, [95, 52, 18, 39, 9], ⟨269, true, (80997/500000)⟩⟩]
def state68 : List Endpoint := [⟨269, true, (80997/500000)⟩, ⟨126, true, (22019/125000)⟩, ⟨29, true, (108951/1000000)⟩, ⟨569, true, (42219/125000)⟩, ⟨156, true, (344819/1000000)⟩, ⟨148, true, (90259/250000)⟩, ⟨146, true, (24163/62500)⟩, ⟨259, true, (443229/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 4, [13, 92, 97, 93, 75], ⟨138, true, (79/625)⟩⟩, ⟨.polynomial 81, [49, 58, 21, 87, 71], ⟨145, true, (7731/62500)⟩⟩, ⟨.polynomial 6, [108, 59, 101, 22, 81], ⟨129, true, (103929/1000000)⟩⟩, ⟨.polynomial 7, [48, 87, 102, 94, 81], ⟨139, true, (134201/1000000)⟩⟩, ⟨.polynomial 77, [45, 86, 57, 89, 36], ⟨479, true, (12337/100000)⟩⟩, ⟨.polynomial 9, [24, 89, 2, 91, 72], ⟨149, true, (101159/1000000)⟩⟩, ⟨.polynomial 10, [88, 110, 94, 22, 2, 106, 83], ⟨137, true, (153983/1000000)⟩⟩, ⟨.polynomial 63, [55, 32, 5, 31, 27, 107, 76], ⟨47, true, (94751/500000)⟩⟩]
def state69 : List Endpoint := [⟨47, true, (94751/500000)⟩, ⟨137, true, (153983/1000000)⟩, ⟨149, true, (101159/1000000)⟩, ⟨479, true, (12337/100000)⟩, ⟨139, true, (134201/1000000)⟩, ⟨129, true, (103929/1000000)⟩, ⟨145, true, (7731/62500)⟩, ⟨138, true, (79/625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 75, [99, 106, 12, 110, 97, 23, 84], ⟨356, true, (21229/125000)⟩⟩, ⟨.polynomial 14, [98, 17, 42, 18, 8, 104, 83], ⟨168, true, (123373/1000000)⟩⟩, ⟨.polynomial 64, [30, 43, 15, 47, 56, 99, 76], ⟨346, true, (158663/1000000)⟩⟩, ⟨.polynomial 20, [115, 96, 111, 104, 29, 9, 90], ⟨357, true, (93027/500000)⟩⟩, ⟨.polynomial 21, [112, 17, 26, 10, 27, 97, 91], ⟨578, true, (80379/500000)⟩⟩, ⟨.polynomial 65, [53, 7, 48, 33, 13, 98, 24], ⟨279, true, (21059/125000)⟩⟩, ⟨.polynomial 66, [121, 17, 63, 109, 16, 69, 84], ⟨56, true, (22877/125000)⟩⟩, ⟨.polynomial 23, [122, 65, 35, 115, 121, 44, 94], ⟨257, true, (4523/31250)⟩⟩]
def state70 : List Endpoint := [⟨257, true, (4523/31250)⟩, ⟨56, true, (22877/125000)⟩, ⟨279, true, (21059/125000)⟩, ⟨578, true, (80379/500000)⟩, ⟨357, true, (93027/500000)⟩, ⟨346, true, (158663/1000000)⟩, ⟨168, true, (123373/1000000)⟩, ⟨356, true, (21229/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨257, true, (4523/31250)⟩, ⟨56, true, (22877/125000)⟩, ⟨279, true, (21059/125000)⟩, ⟨578, true, (80379/500000)⟩, ⟨357, true, (93027/500000)⟩, ⟨346, true, (158663/1000000)⟩, ⟨168, true, (123373/1000000)⟩, ⟨356, true, (21229/125000)⟩, ⟨47, true, (94751/500000)⟩, ⟨137, true, (153983/1000000)⟩, ⟨149, true, (101159/1000000)⟩, ⟨479, true, (12337/100000)⟩, ⟨139, true, (134201/1000000)⟩, ⟨129, true, (103929/1000000)⟩, ⟨145, true, (7731/62500)⟩, ⟨138, true, (79/625)⟩, ⟨126, true, (22019/125000)⟩, ⟨569, true, (42219/125000)⟩, ⟨148, true, (90259/250000)⟩, ⟨146, true, (24163/62500)⟩, ⟨259, true, (443229/1000000)⟩, ⟨258, true, (93117/250000)⟩, ⟨247, false, (279327/500000)⟩, ⟨237, true, (168911/500000)⟩, ⟨78, true, (44949/125000)⟩, ⟨48, true, (44179/125000)⟩, ⟨124, true, (148069/200000)⟩, ⟨367, true, (25567/250000)⟩, ⟨127, true, (224841/1000000)⟩, ⟨579, true, (130431/1000000)⟩, ⟨27, true, (8277/62500)⟩, ⟨17, true, (179439/1000000)⟩, ⟨237, false, (11799/20000)⟩, ⟨457, true, (94707/1000000)⟩, ⟨378, true, (107237/1000000)⟩, ⟨16, true, (37049/200000)⟩, ⟨236, true, (32719/250000)⟩, ⟨245, true, (24451/62500)⟩, ⟨456, true, (6413/31250)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (5177391941/6300100000)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (25817895549/31500500000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 26, 28, 30, 33, 36, 37, 38, 39, 40, 41, 43, 45, 47, 50, 53, 64, 71, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 67, [37, 57, 61, 28, 20, 60, 46], ⟨157, true, (22479/200000)⟩⟩, ⟨.polynomial 28, [9, 32, 61], ⟨14, true, (461941/1000000)⟩⟩, ⟨.polynomial 68, [77, 33, 1], ⟨15, true, (192417/500000)⟩⟩, ⟨.polynomial 31, [39, 19, 67], ⟨123, true, (100007/250000)⟩⟩, ⟨.polynomial 79, [51, 75, 20], ⟨146, false, (607343/1000000)⟩⟩, ⟨.polynomial 39, [4, 8, 63], ⟨158, true, (366153/1000000)⟩⟩, ⟨.polynomial 70, [29, 28], ⟨234, true, (153339/1000000)⟩⟩, ⟨.polynomial 71, [4], ⟨13, true, (192417/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (192417/500000)⟩, ⟨234, true, (153339/1000000)⟩, ⟨158, true, (366153/1000000)⟩, ⟨146, false, (607343/1000000)⟩, ⟨123, true, (100007/250000)⟩, ⟨15, true, (192417/500000)⟩, ⟨14, true, (461941/1000000)⟩, ⟨157, true, (22479/200000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 82, [22], ⟨134, false, (54769/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 14, 85, 86, 84, 13, 42], ⟨567, true, (12969/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 74, 45, 87, 35, 77, 28], ⟨468, true, (167467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 75, 46, 88, 35, 45, 69], ⟨678, true, (134561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [65, 11, 43, 87, 93, 49, 38], ⟨247, true, (187259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 12, 44, 88, 92, 83, 29], ⟨267, true, (104717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 13, 45, 89, 90, 52, 33], ⟨467, true, (82441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [68, 14, 46, 90, 40, 77, 33], ⟨478, true, (2189/12500)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (2189/12500)⟩, ⟨467, true, (82441/500000)⟩, ⟨267, true, (104717/1000000)⟩, ⟨247, true, (187259/500000)⟩, ⟨678, true, (134561/1000000)⟩, ⟨468, true, (167467/1000000)⟩, ⟨567, true, (12969/125000)⟩, ⟨134, false, (54769/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 22, 89, 51, 98, 12, 88], ⟨236, true, (3273/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [66, 81, 33, 0, 38, 82, 11], ⟨568, true, (46641/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 82, 34, 1, 20, 81, 75], ⟨679, true, (51817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [51, 46, 5, 2, 32, 31, 76], ⟨169, true, (102207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 58, 90, 91, 100, 18, 17], ⟨16, true, (185371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 40, 37, 92, 93, 88, 36], ⟨368, true, (96543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [69, 82, 50, 9, 69], ⟨127, false, (408977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [70, 83, 51, 10, 16, 91], ⟨347, true, (7147/31250)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (7147/31250)⟩, ⟨127, false, (408977/1000000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨16, true, (185371/1000000)⟩, ⟨169, true, (102207/1000000)⟩, ⟨679, true, (51817/500000)⟩, ⟨568, true, (46641/250000)⟩, ⟨236, true, (3273/25000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [46, 9, 10, 95, 50, 52], ⟨126, true, (176203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [71, 36, 27, 12, 62, 86], ⟨457, true, (94803/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [70, 8, 95, 96, 56, 101, 50], ⟨67, true, (132121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [18, 87, 36, 3, 78, 76], ⟨237, false, (589947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 39, 91, 4, 92, 47, 8], ⟨167, true, (128857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 58, 92, 33, 21, 26, 103], ⟨17, true, (89797/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 1, 15, 90, 111, 110, 109], ⟨27, true, (66231/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 2, 16, 91, 92, 90, 48], ⟨579, true, (130477/1000000)⟩⟩]
def state74 : List Endpoint := [⟨579, true, (130477/1000000)⟩, ⟨27, true, (66231/500000)⟩, ⟨17, true, (89797/500000)⟩, ⟨167, true, (128857/1000000)⟩, ⟨237, false, (589947/1000000)⟩, ⟨67, true, (132121/1000000)⟩, ⟨457, true, (94803/1000000)⟩, ⟨126, true, (176203/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨579, true, (130477/1000000)⟩, ⟨27, true, (66231/500000)⟩, ⟨17, true, (89797/500000)⟩, ⟨167, true, (128857/1000000)⟩, ⟨237, false, (589947/1000000)⟩, ⟨67, true, (132121/1000000)⟩, ⟨457, true, (94803/1000000)⟩, ⟨126, true, (176203/1000000)⟩, ⟨127, false, (408977/1000000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨16, true, (185371/1000000)⟩, ⟨679, true, (51817/500000)⟩, ⟨568, true, (46641/250000)⟩, ⟨236, true, (3273/25000)⟩, ⟨478, true, (2189/12500)⟩, ⟨467, true, (82441/500000)⟩, ⟨267, true, (104717/1000000)⟩, ⟨247, true, (187259/500000)⟩, ⟨678, true, (134561/1000000)⟩, ⟨468, true, (167467/1000000)⟩, ⟨567, true, (12969/125000)⟩, ⟨13, true, (192417/500000)⟩, ⟨157, true, (22479/200000)⟩, ⟨257, true, (4523/31250)⟩, ⟨56, true, (22877/125000)⟩, ⟨279, true, (21059/125000)⟩, ⟨578, true, (80379/500000)⟩, ⟨356, true, (21229/125000)⟩, ⟨149, true, (101159/1000000)⟩, ⟨479, true, (12337/100000)⟩, ⟨129, true, (103929/1000000)⟩, ⟨124, true, (148069/200000)⟩, ⟨245, true, (24451/62500)⟩, ⟨456, true, (6413/31250)⟩, ⟨469, false, (309219/500000)⟩, ⟨158, false, (25597537629/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (14256007/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14346383369/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 31, 32, 33, 34, 35, 39, 42, 43, 45, 58, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 11, 29, 15, 31, 7, 30], ⟨127, true, (224993/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 52, 27, 23, 28, 58, 10], ⟨367, true, (102283/1000000)⟩⟩, ⟨.polynomial 42, [18, 5], ⟨124, true, (92553/125000)⟩⟩, ⟨.polynomial 43, [19, 14], ⟨249, true, (715201/1000000)⟩⟩, ⟨.polynomial 45, [74, 9, 2], ⟨37, true, (81851/250000)⟩⟩, ⟨.polynomial 46, [74, 71, 24], ⟨48, true, (353467/1000000)⟩⟩, ⟨.polynomial 49, [30, 72, 18], ⟨58, true, (23129/50000)⟩⟩, ⟨.polynomial 50, [12, 73, 25], ⟨78, true, (179841/500000)⟩⟩]
def state75 : List Endpoint := [⟨78, true, (179841/500000)⟩, ⟨58, true, (23129/50000)⟩, ⟨48, true, (353467/1000000)⟩, ⟨37, true, (81851/250000)⟩, ⟨249, true, (715201/1000000)⟩, ⟨124, true, (92553/125000)⟩, ⟨367, true, (102283/1000000)⟩, ⟨127, true, (224993/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 52, [21, 15, 65], ⟨123, true, (400123/1000000)⟩⟩, ⟨.polynomial 53, [22, 25, 7], ⟨237, true, (1056/3125)⟩⟩, ⟨.polynomial 80, [51, 74, 17], ⟨146, false, (151823/250000)⟩⟩, ⟨.polynomial 54, [52, 10, 64], ⟨247, false, (279251/500000)⟩⟩, ⟨.polynomial 55, [35, 11, 34], ⟨125, true, (120531/250000)⟩⟩, ⟨.polynomial 56, [76, 75, 25], ⟨258, true, (93141/250000)⟩⟩, ⟨.polynomial 57, [37, 39, 14], ⟨259, true, (88737/200000)⟩⟩, ⟨.polynomial 72, [68, 30, 18], ⟨146, true, (386739/1000000)⟩⟩]
def state76 : List Endpoint := [⟨146, true, (386739/1000000)⟩, ⟨259, true, (88737/200000)⟩, ⟨258, true, (93141/250000)⟩, ⟨125, true, (120531/250000)⟩, ⟨247, false, (279251/500000)⟩, ⟨146, false, (151823/250000)⟩, ⟨237, true, (1056/3125)⟩, ⟨123, true, (400123/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 58, [69, 30, 67], ⟨148, true, (2257/6250)⟩⟩, ⟨.polynomial 59, [37, 17, 28], ⟨569, true, (337863/1000000)⟩⟩, ⟨.polynomial 74, [15, 34, 82, 17, 6], ⟨126, true, (176291/1000000)⟩⟩, ⟨.polynomial 83, [83, 44, 15, 35, 7], ⟨269, true, (3243/20000)⟩⟩, ⟨.polynomial 4, [11, 80, 85, 81, 65], ⟨138, true, (63219/500000)⟩⟩, ⟨.polynomial 81, [53, 49, 18, 75, 61], ⟨145, true, (123713/1000000)⟩⟩, ⟨.polynomial 6, [95, 50, 89, 19, 70], ⟨129, true, (51971/500000)⟩⟩, ⟨.polynomial 7, [44, 75, 90, 82, 70], ⟨139, true, (6713/50000)⟩⟩]
def state77 : List Endpoint := [⟨139, true, (6713/50000)⟩, ⟨129, true, (51971/500000)⟩, ⟨145, true, (123713/1000000)⟩, ⟨138, true, (63219/500000)⟩, ⟨269, true, (3243/20000)⟩, ⟨126, true, (176291/1000000)⟩, ⟨569, true, (337863/1000000)⟩, ⟨148, true, (2257/6250)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 77, [41, 74, 49, 77, 32], ⟨479, true, (61737/500000)⟩⟩, ⟨.polynomial 9, [21, 77, 2, 79, 63], ⟨149, true, (10117/100000)⟩⟩, ⟨.polynomial 63, [58, 28, 4, 27, 23, 94, 65], ⟨47, true, (23699/125000)⟩⟩, ⟨.polynomial 14, [84, 13, 36, 14, 6, 90, 71], ⟨168, true, (24689/200000)⟩⟩, ⟨.polynomial 20, [99, 81, 96, 89, 23, 6, 76], ⟨357, true, (18607/100000)⟩⟩, ⟨.polynomial 21, [97, 12, 21, 7, 22, 82, 77], ⟨578, true, (160827/1000000)⟩⟩, ⟨.polynomial 65, [46, 4, 41, 27, 10, 83, 19], ⟨279, true, (168629/1000000)⟩⟩, ⟨.polynomial 23, [105, 53, 28, 99, 104, 37, 79], ⟨257, true, (72401/500000)⟩⟩]
def state78 : List Endpoint := [⟨257, true, (72401/500000)⟩, ⟨279, true, (168629/1000000)⟩, ⟨578, true, (160827/1000000)⟩, ⟨357, true, (18607/100000)⟩, ⟨168, true, (24689/200000)⟩, ⟨47, true, (23699/125000)⟩, ⟨149, true, (10117/100000)⟩, ⟨479, true, (61737/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨257, true, (72401/500000)⟩, ⟨279, true, (168629/1000000)⟩, ⟨578, true, (160827/1000000)⟩, ⟨357, true, (18607/100000)⟩, ⟨168, true, (24689/200000)⟩, ⟨47, true, (23699/125000)⟩, ⟨149, true, (10117/100000)⟩, ⟨479, true, (61737/500000)⟩, ⟨139, true, (6713/50000)⟩, ⟨129, true, (51971/500000)⟩, ⟨138, true, (63219/500000)⟩, ⟨126, true, (176291/1000000)⟩, ⟨569, true, (337863/1000000)⟩, ⟨148, true, (2257/6250)⟩, ⟨146, true, (386739/1000000)⟩, ⟨259, true, (88737/200000)⟩, ⟨258, true, (93141/250000)⟩, ⟨247, false, (279251/500000)⟩, ⟨237, true, (1056/3125)⟩, ⟨48, true, (353467/1000000)⟩, ⟨124, true, (92553/125000)⟩, ⟨367, true, (102283/1000000)⟩, ⟨127, true, (224993/1000000)⟩, ⟨579, true, (130477/1000000)⟩, ⟨17, true, (89797/500000)⟩, ⟨237, false, (589947/1000000)⟩, ⟨16, true, (185371/1000000)⟩, ⟨236, true, (3273/25000)⟩, ⟨245, true, (24451/62500)⟩, ⟨456, true, (6413/31250)⟩, ⟨469, false, (309219/500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5167447823/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16698271710619/25100000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 20, 22, 26, 29, 30, 31, 32, 34, 36, 42, 45, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 67, [28, 45, 49, 22, 15, 48, 35], ⟨157, true, (112459/1000000)⟩⟩, ⟨.polynomial 28, [6, 25, 49], ⟨14, true, (231093/500000)⟩⟩, ⟨.polynomial 68, [64, 26, 1], ⟨15, true, (385053/1000000)⟩⟩, ⟨.polynomial 31, [30, 14, 55], ⟨123, true, (400211/1000000)⟩⟩, ⟨.polynomial 79, [40, 62, 15], ⟨146, false, (151801/250000)⟩⟩, ⟨.polynomial 39, [4, 7, 51], ⟨158, true, (183143/500000)⟩⟩, ⟨.polynomial 70, [24, 23], ⟨234, true, (76717/500000)⟩⟩, ⟨.polynomial 71, [4], ⟨13, true, (385053/1000000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (385053/1000000)⟩, ⟨234, true, (76717/500000)⟩, ⟨158, true, (183143/500000)⟩, ⟨146, false, (151801/250000)⟩, ⟨123, true, (400211/1000000)⟩, ⟨15, true, (385053/1000000)⟩, ⟨14, true, (231093/500000)⟩, ⟨157, true, (112459/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 60, 34, 72, 27, 62, 21], ⟨468, true, (167483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 8, 33, 71, 76, 37, 29], ⟨247, true, (74911/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 9, 34, 72, 75, 67, 21], ⟨267, true, (3273/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 10, 35, 73, 74, 40, 25], ⟨467, true, (82463/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [54, 11, 36, 74, 31, 62, 25], ⟨478, true, (175163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 17, 73, 39, 81, 9, 72], ⟨236, true, (65471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 66, 25, 0, 30, 67, 8], ⟨568, true, (186613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 67, 26, 1, 16, 66, 60], ⟨679, true, (12957/125000)⟩⟩]
def state80 : List Endpoint := [⟨679, true, (12957/125000)⟩, ⟨568, true, (186613/1000000)⟩, ⟨236, true, (65471/500000)⟩, ⟨478, true, (175163/1000000)⟩, ⟨467, true, (82463/500000)⟩, ⟨267, true, (3273/31250)⟩, ⟨247, true, (74911/200000)⟩, ⟨468, true, (167483/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [41, 37, 5, 2, 25, 24, 61], ⟨169, true, (51111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [54, 46, 74, 75, 83, 15, 14], ⟨16, true, (46359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 32, 29, 76, 77, 72, 28], ⟨368, true, (96547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [55, 67, 41, 9, 12, 74], ⟨347, true, (45747/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [37, 8, 9, 78, 40, 42], ⟨126, true, (44079/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [56, 28, 22, 11, 49, 70], ⟨457, true, (94853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 29, 73, 2, 74, 36, 5], ⟨167, true, (128877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 46, 74, 26, 15, 20, 84], ⟨17, true, (179677/1000000)⟩⟩]
def state81 : List Endpoint := [⟨17, true, (179677/1000000)⟩, ⟨167, true, (128877/1000000)⟩, ⟨457, true, (94853/1000000)⟩, ⟨126, true, (44079/250000)⟩, ⟨347, true, (45747/200000)⟩, ⟨368, true, (96547/1000000)⟩, ⟨16, true, (46359/250000)⟩, ⟨169, true, (51111/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨17, true, (179677/1000000)⟩, ⟨167, true, (128877/1000000)⟩, ⟨457, true, (94853/1000000)⟩, ⟨126, true, (44079/250000)⟩, ⟨368, true, (96547/1000000)⟩, ⟨16, true, (46359/250000)⟩, ⟨679, true, (12957/125000)⟩, ⟨568, true, (186613/1000000)⟩, ⟨236, true, (65471/500000)⟩, ⟨478, true, (175163/1000000)⟩, ⟨467, true, (82463/500000)⟩, ⟨267, true, (3273/31250)⟩, ⟨468, true, (167483/1000000)⟩, ⟨146, false, (151801/250000)⟩, ⟨157, true, (112459/1000000)⟩, ⟨257, true, (72401/500000)⟩, ⟨279, true, (168629/1000000)⟩, ⟨149, true, (10117/100000)⟩, ⟨479, true, (61737/500000)⟩, ⟨129, true, (51971/500000)⟩, ⟨569, true, (337863/1000000)⟩, ⟨124, true, (92553/125000)⟩, ⟨245, true, (24451/62500)⟩, ⟨469, false, (309219/500000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (5167447823/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (62394311/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 15, 19, 23, 24, 25, 30, 31, 33, 36, 44, 52, 54, 57, 58, 59, 60, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [13, 1, 10, 36, 52, 51, 50], ⟨27, true, (132477/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 2, 11, 37, 38, 36, 21], ⟨579, true, (130503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [25, 8, 20, 12, 23, 5, 21], ⟨127, true, (14067/62500)⟩⟩, ⟨.polynomial 42, [14, 4], ⟨124, true, (740463/1000000)⟩⟩, ⟨.polynomial 43, [15, 10], ⟨249, true, (357621/500000)⟩⟩, ⟨.polynomial 46, [54, 51, 17], ⟨48, true, (353483/1000000)⟩⟩, ⟨.polynomial 52, [14, 9, 45], ⟨123, true, (200129/500000)⟩⟩, ⟨.polynomial 80, [34, 51, 10], ⟨146, false, (607179/1000000)⟩⟩]
def state82 : List Endpoint := [⟨146, false, (607179/1000000)⟩, ⟨123, true, (200129/500000)⟩, ⟨48, true, (353483/1000000)⟩, ⟨249, true, (357621/500000)⟩, ⟨124, true, (740463/1000000)⟩, ⟨127, true, (14067/62500)⟩, ⟨579, true, (130503/1000000)⟩, ⟨27, true, (132477/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [35, 5, 44], ⟨247, false, (558423/1000000)⟩⟩, ⟨.polynomial 55, [24, 6, 23], ⟨125, true, (482333/1000000)⟩⟩, ⟨.polynomial 56, [53, 52, 17], ⟨258, true, (372613/1000000)⟩⟩, ⟨.polynomial 58, [47, 20, 45], ⟨148, true, (361163/1000000)⟩⟩, ⟨.polynomial 74, [8, 23, 56, 9, 3], ⟨126, true, (88181/500000)⟩⟩, ⟨.polynomial 83, [57, 29, 8, 24, 4], ⟨269, true, (20279/125000)⟩⟩, ⟨.polynomial 4, [7, 54, 59, 55, 44], ⟨138, true, (126457/1000000)⟩⟩, ⟨.polynomial 81, [37, 32, 11, 52, 41], ⟨145, true, (61861/500000)⟩⟩]
def state83 : List Endpoint := [⟨145, true, (61861/500000)⟩, ⟨138, true, (126457/1000000)⟩, ⟨269, true, (20279/125000)⟩, ⟨126, true, (88181/500000)⟩, ⟨148, true, (361163/1000000)⟩, ⟨258, true, (372613/1000000)⟩, ⟨125, true, (482333/1000000)⟩, ⟨247, false, (558423/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 6, [67, 33, 63, 12, 48], ⟨129, true, (25987/250000)⟩⟩, ⟨.polynomial 9, [12, 52, 0, 54, 41], ⟨149, true, (12647/125000)⟩⟩, ⟨.polynomial 63, [40, 18, 2, 17, 14, 66, 43], ⟨47, true, (189639/1000000)⟩⟩, ⟨.polynomial 14, [58, 8, 23, 9, 4, 62, 48], ⟨168, true, (123483/1000000)⟩⟩, ⟨.polynomial 65, [31, 2, 26, 16, 6, 56, 12], ⟨279, true, (168711/1000000)⟩⟩, ⟨.polynomial 23, [73, 35, 17, 69, 72, 23, 53], ⟨257, true, (36209/250000)⟩⟩, ⟨.polynomial 28, [3, 22, 58], ⟨14, true, (115579/250000)⟩⟩, ⟨.polynomial 31, [31, 10, 62], ⟨123, true, (25019/62500)⟩⟩]
def state84 : List Endpoint := [⟨123, true, (25019/62500)⟩, ⟨14, true, (115579/250000)⟩, ⟨257, true, (36209/250000)⟩, ⟨279, true, (168711/1000000)⟩, ⟨168, true, (123483/1000000)⟩, ⟨47, true, (189639/1000000)⟩, ⟨149, true, (12647/125000)⟩, ⟨129, true, (25987/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨123, true, (25019/62500)⟩, ⟨14, true, (115579/250000)⟩, ⟨257, true, (36209/250000)⟩, ⟨279, true, (168711/1000000)⟩, ⟨168, true, (123483/1000000)⟩, ⟨126, true, (88181/500000)⟩, ⟨148, true, (361163/1000000)⟩, ⟨48, true, (353483/1000000)⟩, ⟨124, true, (740463/1000000)⟩, ⟨579, true, (130503/1000000)⟩, ⟨16, true, (46359/250000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 11, 12, 18, 20, 22, 29, 52, 55, 57, 59, 62, 63, 64, 67, 69, 70, 72, 77] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 34, [2, 3, 9], ⟨259, true, (8881/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [13, 5, 21, 11, 23, 1, 20], ⟨236, true, (65477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [13, 18, 7, 0, 5, 17, 15], ⟨679, true, (25917/250000)⟩⟩]
def state85 : List Endpoint := [⟨679, true, (25917/250000)⟩, ⟨236, true, (65477/500000)⟩, ⟨259, true, (8881/20000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-353483/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-115579/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-25019/62500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-740463/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-8881/20000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-361163/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-25917/250000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (353483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((353483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (115579/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((115579/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (25019/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((25019/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (740463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((740463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (8881/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((8881/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (361163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((361163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨679, true, (25917/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((25917/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(414179/1000000)), ((31/251),(52473/125000)), ((72527/125000),(220/251)), ((119247/250000),(220/251)), ((113511/200000),(220/251)), ((128409/200000),(220/251)), ((78161/250000),(110777/200000)), ((43301/200000),(228873/500000)), ((306501/1000000),(110777/200000)), ((536111/1000000),(156699/200000)), ((745471/1000000),1), ((31/251),(128833/250000)), ((31/251),(86489/200000)), ((199647/250000),1)]

def box0 : Box := [((31/251),(414179/1000000)), ((31/251),(52473/125000)), ((72527/125000),(220/251)), ((119247/250000),(220/251)), ((113511/200000),(220/251)), ((128409/200000),(220/251)), ((39049/125000),(110777/200000)), ((43301/200000),(228999/500000)), ((153181/500000),(110777/200000)), ((133993/250000),(156699/200000)), ((745471/1000000),1), ((31/251),(515681/1000000)), ((31/251),(86489/200000)), ((797503/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(119247/250000)⟩, ⟨1,0,false,(414179/1000000)⟩, ⟨2,1,false,(52473/125000)⟩, ⟨2,2,true,(72527/125000)⟩, ⟨3,5,true,(128409/200000)⟩, ⟨4,4,true,(113511/200000)⟩, ⟨4,12,false,(86489/200000)⟩, ⟨5,10,true,(745471/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,11,false,(128833/250000)⟩, ⟨7,13,true,(199647/250000)⟩, ⟨8,8,true,(306501/1000000)⟩, ⟨9,9,true,(536111/1000000)⟩, ⟨10,6,true,(78161/250000)⟩, ⟨11,7,false,(228873/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact coordinate_bounds p hbox hs hstate85


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmpmpm
