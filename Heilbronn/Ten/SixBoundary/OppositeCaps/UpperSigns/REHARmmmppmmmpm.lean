module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmmmp

/-! The scalar contradiction of the RE/HA route Rmmmppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmmpm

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-194707451889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-21915905153/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3978822111/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-250553456009/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((33772568897/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-86561482399/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22864017609/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-118599/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((26889228231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((13534799491/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((190858139/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-9738119663/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (7,0,3) true) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((82183036323/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (1,8,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (76727659209/100000000000)⟩, ⟨145, false, (86327705279/200000000000)⟩, ⟨139, false, (647287702847/1000000000000)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨258, false, (161658849747/200000000000)⟩, ⟨125, false, (187975636127/250000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨18, false, (356579/500000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨14, false, (356579/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨35, false, (157999/200000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (25284063939/125000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (26675969127/200000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (76435726427/200000000000)⟩, ⟨249, true, (558429631/1600000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (122566717767/1000000000000)⟩, ⟨35, true, (56569/100000)⟩, ⟨34, true, (38116861909/100000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (117687496881/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (76727659209/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((76727659209/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (86327705279/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((86327705279/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (647287702847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((647287702847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (30900810239/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((30900810239/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (43431/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((43431/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (10222342069/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((10222342069/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (43431/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((43431/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (541204309907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((541204309907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (161658849747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((161658849747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (187975636127/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((187975636127/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21141053081/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21141053081/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (12467172567/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((12467172567/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (859171/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((859171/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (356579/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((356579/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (859171/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((859171/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (324583/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((324583/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (356579/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((356579/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (61883138091/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((61883138091/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (23845965461/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((23845965461/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (157999/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((157999/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (536603740871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((536603740871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (166786898531/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((166786898531/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (166786898531/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((166786898531/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (25284063939/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-25284063939/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (26675969127/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-26675969127/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (2277657931/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2277657931/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (56569/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-56569/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (76435726427/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-76435726427/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (558429631/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-558429631/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (122566717767/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-122566717767/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (56569/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-56569/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (38116861909/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-38116861909/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (117687496881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmmmp.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-117687496881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (-1,[18, 568]), (1,[68, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (1,[567, 18]), (-1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 72, 55], ⟨24, true, (303687/1000000)⟩⟩, ⟨.polynomial 1, [72, 69, 38], ⟨45, true, (319379/1000000)⟩⟩, ⟨.polynomial 2, [32, 30, 27], ⟨158, true, (24267/62500)⟩⟩, ⟨.polynomial 3, [84, 70, 83, 77, 22], ⟨28, true, (24997/200000)⟩⟩, ⟨.polynomial 4, [71, 67, 70, 68, 16], ⟨15, true, (105321/1000000)⟩⟩, ⟨.polynomial 5, [86, 61, 84, 65, 27], ⟨123, true, (109707/1000000)⟩⟩, ⟨.polynomial 6, [87, 49, 81, 64, 24], ⟨235, true, (32943/200000)⟩⟩, ⟨.polynomial 7, [1, 53, 65, 54, 10], ⟨234, true, (120943/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (120943/1000000)⟩, ⟨235, true, (32943/200000)⟩, ⟨123, true, (109707/1000000)⟩, ⟨15, true, (105321/1000000)⟩, ⟨28, true, (24997/200000)⟩, ⟨158, true, (24267/62500)⟩, ⟨45, true, (319379/1000000)⟩, ⟨24, true, (303687/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 63, 80, 64, 30], ⟨146, true, (27127/200000)⟩⟩, ⟨.polynomial 9, [1, 0, 64, 56, 19], ⟨346, true, (95721/1000000)⟩⟩, ⟨.polynomial 10, [77, 45, 76, 46, 27], ⟨589, true, (1848/15625)⟩⟩, ⟨.polynomial 11, [6, 0, 78, 40, 11], ⟨59, true, (100353/1000000)⟩⟩, ⟨.polynomial 12, [69, 41, 64, 47, 13], ⟨259, true, (17807/125000)⟩⟩, ⟨.polynomial 13, [61, 42, 58, 48, 14], ⟨359, true, (36399/200000)⟩⟩, ⟨.polynomial 14, [70, 43, 64, 53, 23], ⟨149, true, (153449/1000000)⟩⟩, ⟨.polynomial 15, [62, 39, 56, 49, 18], ⟨147, true, (73209/500000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (73209/500000)⟩, ⟨149, true, (153449/1000000)⟩, ⟨359, true, (36399/200000)⟩, ⟨259, true, (17807/125000)⟩, ⟨59, true, (100353/1000000)⟩, ⟨589, true, (1848/15625)⟩, ⟨346, true, (95721/1000000)⟩, ⟨146, true, (27127/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 40, 57, 13, 19], ⟨157, true, (143553/1000000)⟩⟩, ⟨.polynomial 17, [13, 60, 84, 75, 25], ⟨38, true, (12299/100000)⟩⟩, ⟨.polynomial 18, [85, 43, 82, 46, 18], ⟨68, true, (23587/200000)⟩⟩, ⟨.polynomial 19, [60, 89, 43, 95, 59, 90, 35], ⟨378, true, (122473/1000000)⟩⟩, ⟨.polynomial 20, [18, 69, 88, 73, 91, 7, 40], ⟨457, true, (14053/100000)⟩⟩, ⟨.polynomial 21, [20, 65, 76, 96, 93, 14, 27], ⟨26, true, (27679/125000)⟩⟩, ⟨.polynomial 22, [99, 8, 71, 97, 83, 15, 42], ⟨357, true, (15813/100000)⟩⟩, ⟨.polynomial 23, [79, 67, 14, 16, 78, 68, 29], ⟨126, true, (321181/1000000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (321181/1000000)⟩, ⟨357, true, (15813/100000)⟩, ⟨26, true, (27679/125000)⟩, ⟨457, true, (14053/100000)⟩, ⟨378, true, (122473/1000000)⟩, ⟨68, true, (23587/200000)⟩, ⟨38, true, (12299/100000)⟩, ⟨157, true, (143553/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 1, 57, 17, 78, 68, 30], ⟨267, true, (64437/500000)⟩⟩, ⟨.polynomial 25, [54, 15, 10, 69, 60, 67, 26], ⟨369, true, (56899/500000)⟩⟩, ⟨.polynomial 26, [19, 17, 70, 82, 85, 65, 31], ⟨256, true, (126963/1000000)⟩⟩, ⟨.polynomial 27, [96, 51, 89, 24, 95, 52, 40], ⟨567, true, (99143/1000000)⟩⟩, ⟨.polynomial 28, [103, 51, 71, 90, 10, 0, 42], ⟨367, true, (13203/125000)⟩⟩, ⟨.polynomial 29, [77, 55, 68, 0, 74, 62, 34], ⟨567, true, (119593/1000000)⟩⟩, ⟨.polynomial 30, [111, 57, 23, 91, 105, 79, 51], ⟨379, true, (57391/500000)⟩⟩, ⟨.polynomial 31, [9, 103, 86], ⟨24, true, (50929/125000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (50929/125000)⟩, ⟨379, true, (57391/500000)⟩, ⟨567, true, (119593/1000000)⟩, ⟨367, true, (13203/125000)⟩, ⟨567, true, (99143/1000000)⟩, ⟨256, true, (126963/1000000)⟩, ⟨369, true, (56899/500000)⟩, ⟨267, true, (64437/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (50929/125000)⟩, ⟨379, true, (57391/500000)⟩, ⟨567, true, (119593/1000000)⟩, ⟨367, true, (13203/125000)⟩, ⟨256, true, (126963/1000000)⟩, ⟨369, true, (56899/500000)⟩, ⟨267, true, (64437/500000)⟩, ⟨126, true, (321181/1000000)⟩, ⟨26, true, (27679/125000)⟩, ⟨457, true, (14053/100000)⟩, ⟨378, true, (122473/1000000)⟩, ⟨68, true, (23587/200000)⟩, ⟨157, true, (143553/1000000)⟩, ⟨147, true, (73209/500000)⟩, ⟨359, true, (36399/200000)⟩, ⟨259, true, (17807/125000)⟩, ⟨59, true, (100353/1000000)⟩, ⟨346, true, (95721/1000000)⟩, ⟨146, true, (27127/200000)⟩, ⟨234, true, (120943/1000000)⟩, ⟨235, true, (32943/200000)⟩, ⟨139, false, (647287702847/1000000000000)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (76435726427/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24, 25, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 90, 93, 94, 95, 97, 99, 100, 103, 104, 107, 109, 111, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 68, 9], ⟨45, true, (32653/100000)⟩⟩, ⟨.polynomial 33, [70, 67, 14], ⟨14, true, (166209/500000)⟩⟩, ⟨.polynomial 34, [70, 66, 4], ⟨56, true, (305593/1000000)⟩⟩, ⟨.polynomial 35, [63, 7, 51], ⟨245, true, (312963/1000000)⟩⟩, ⟨.polynomial 36, [64, 10, 49], ⟨247, true, (157437/500000)⟩⟩, ⟨.polynomial 37, [22, 57, 53], ⟨345, true, (281721/1000000)⟩⟩, ⟨.polynomial 38, [30, 56, 19], ⟨347, false, (57837/100000)⟩⟩, ⟨.polynomial 39, [24, 10, 52], ⟨347, true, (58869/200000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (58869/200000)⟩, ⟨347, false, (57837/100000)⟩, ⟨345, true, (281721/1000000)⟩, ⟨247, true, (157437/500000)⟩, ⟨245, true, (312963/1000000)⟩, ⟨56, true, (305593/1000000)⟩, ⟨14, true, (166209/500000)⟩, ⟨45, true, (32653/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [58, 11, 48], ⟨136, true, (36453/125000)⟩⟩, ⟨.polynomial 41, [59, 19, 47], ⟨138, true, (308473/1000000)⟩⟩, ⟨.polynomial 42, [28, 54, 49], ⟨148, true, (64327/200000)⟩⟩, ⟨.polynomial 43, [9, 43], ⟨15, true, (32833/250000)⟩⟩, ⟨.polynomial 44, [7, 40], ⟨257, true, (123007/1000000)⟩⟩, ⟨.polynomial 45, [32], ⟨123, true, (120943/1000000)⟩⟩, ⟨.polynomial 46, [69], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 47, [9], ⟨135, false, (718279/1000000)⟩⟩]
def state5 : List Endpoint := [⟨135, false, (718279/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (120943/1000000)⟩, ⟨257, true, (123007/1000000)⟩, ⟨15, true, (32833/250000)⟩, ⟨148, true, (64327/200000)⟩, ⟨138, true, (308473/1000000)⟩, ⟨136, true, (36453/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [52, 76, 86, 24, 14, 77], ⟨146, true, (71541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [53, 77, 87, 25, 33, 32, 63], ⟨569, true, (100919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [53, 5, 86, 90, 83, 75, 60], ⟨179, true, (7433/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [53, 75, 82, 91, 90, 39, 33], ⟨357, true, (237203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [54, 76, 83, 92, 19, 16, 66], ⟨457, true, (34319/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [55, 77, 84, 93, 18, 25, 3], ⟨567, true, (28181/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 1, 90, 91, 96, 41, 42], ⟨237, true, (13497/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [55, 2, 91, 92, 53, 70], ⟨578, false, (586957/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, false, (586957/1000000)⟩, ⟨237, true, (13497/125000)⟩, ⟨567, true, (28181/200000)⟩, ⟨457, true, (34319/200000)⟩, ⟨357, true, (237203/1000000)⟩, ⟨179, true, (7433/62500)⟩, ⟨569, true, (100919/1000000)⟩, ⟨146, true, (71541/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 65, 35, 21, 98, 44, 86], ⟨236, true, (25711/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 73, 29, 85, 87, 79, 76], ⟨368, true, (120749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 9, 33, 86, 45, 81], ⟨346, true, (48393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 40, 85, 22, 89, 81, 17], ⟨378, true, (173231/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [54, 9, 84, 86, 3, 19, 33], ⟨367, true, (68583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [54, 77, 81, 2, 6, 24, 16], ⟨267, true, (155629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 43, 80, 22, 104, 30, 103], ⟨27, true, (128757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 44, 81, 23, 45, 77, 73], ⟨579, true, (108933/1000000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (108933/1000000)⟩, ⟨27, true, (128757/1000000)⟩, ⟨267, true, (155629/1000000)⟩, ⟨367, true, (68583/500000)⟩, ⟨378, true, (173231/1000000)⟩, ⟨346, true, (48393/500000)⟩, ⟨368, true, (120749/1000000)⟩, ⟨236, true, (25711/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (108933/1000000)⟩, ⟨27, true, (128757/1000000)⟩, ⟨267, true, (155629/1000000)⟩, ⟨367, true, (68583/500000)⟩, ⟨378, true, (173231/1000000)⟩, ⟨346, true, (48393/500000)⟩, ⟨368, true, (120749/1000000)⟩, ⟨578, false, (586957/1000000)⟩, ⟨237, true, (13497/125000)⟩, ⟨567, true, (28181/200000)⟩, ⟨457, true, (34319/200000)⟩, ⟨357, true, (237203/1000000)⟩, ⟨179, true, (7433/62500)⟩, ⟨146, true, (71541/500000)⟩, ⟨135, false, (718279/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (120943/1000000)⟩, ⟨15, true, (32833/250000)⟩, ⟨148, true, (64327/200000)⟩, ⟨347, false, (57837/100000)⟩, ⟨245, true, (312963/1000000)⟩, ⟨24, true, (50929/125000)⟩, ⟨379, true, (57391/500000)⟩, ⟨157, true, (143553/1000000)⟩, ⟨359, true, (36399/200000)⟩, ⟨235, true, (32943/200000)⟩, ⟨139, false, (647287702847/1000000000000)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (76435726427/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 25, 28, 32, 33, 44, 46, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 50, 3, 5, 56, 53, 23], ⟨156, true, (220599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [20, 51, 4, 6, 25, 52, 1], ⟨569, true, (13747/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [30, 48, 8, 57, 16, 29], ⟨136, false, (543003/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 48, 6, 57, 27, 50, 1], ⟨579, true, (111149/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [31, 47, 8, 58, 33, 61], ⟨347, false, (557669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [32, 48, 9, 59, 63, 23], ⟨147, true, (76417/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [13, 48, 52, 15, 31, 14, 69], ⟨236, true, (21347/200000)⟩⟩, ⟨.polynomial 1, [76, 75, 17], ⟨45, true, (71519/200000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (71519/200000)⟩, ⟨236, true, (21347/200000)⟩, ⟨147, true, (76417/500000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨579, true, (111149/1000000)⟩, ⟨136, false, (543003/1000000)⟩, ⟨569, true, (13747/125000)⟩, ⟨156, true, (220599/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [77, 74, 2], ⟨14, true, (169417/500000)⟩⟩, ⟨.polynomial 49, [77, 73, 18], ⟨56, true, (65381/200000)⟩⟩, ⟨.polynomial 50, [71, 12, 60], ⟨247, true, (341629/1000000)⟩⟩, ⟨.polynomial 51, [16, 66, 63], ⟨345, true, (141393/500000)⟩⟩, ⟨.polynomial 52, [67, 18, 58], ⟨358, true, (306749/1000000)⟩⟩, ⟨.polynomial 53, [67, 16, 58], ⟨136, true, (161583/500000)⟩⟩, ⟨.polynomial 54, [68, 18, 57], ⟨138, true, (359231/1000000)⟩⟩, ⟨.polynomial 55, [69, 37, 27], ⟨139, true, (32671/100000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (32671/100000)⟩, ⟨138, true, (359231/1000000)⟩, ⟨136, true, (161583/500000)⟩, ⟨358, true, (306749/1000000)⟩, ⟨345, true, (141393/500000)⟩, ⟨247, true, (341629/1000000)⟩, ⟨56, true, (65381/200000)⟩, ⟨14, true, (169417/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [29, 65, 60], ⟨148, true, (164541/500000)⟩⟩, ⟨.polynomial 2, [16, 63, 61], ⟨158, true, (406599/1000000)⟩⟩, ⟨.polynomial 6, [91, 5, 89, 81, 56], ⟨235, true, (85063/500000)⟩⟩, ⟨.polynomial 7, [35, 76, 82, 77, 46], ⟨234, true, (122633/1000000)⟩⟩, ⟨.polynomial 57, [12, 81, 90, 40, 61], ⟨456, true, (3739/40000)⟩⟩, ⟨.polynomial 8, [12, 82, 91, 83, 62], ⟨146, true, (17997/125000)⟩⟩, ⟨.polynomial 9, [2, 0, 83, 80, 54], ⟨346, true, (48601/500000)⟩⟩, ⟨.polynomial 58, [15, 70, 40, 74, 38], ⟨59, true, (29719/200000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (29719/200000)⟩, ⟨346, true, (48601/500000)⟩, ⟨146, true, (17997/125000)⟩, ⟨456, true, (3739/40000)⟩, ⟨234, true, (122633/1000000)⟩, ⟨235, true, (85063/500000)⟩, ⟨158, true, (406599/1000000)⟩, ⟨148, true, (164541/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [44, 71, 84, 75, 39], ⟨259, true, (52817/250000)⟩⟩, ⟨.polynomial 13, [13, 72, 81, 76, 40], ⟨359, true, (25787/100000)⟩⟩, ⟨.polynomial 59, [42, 20, 88, 80, 55], ⟨127, true, (4061/40000)⟩⟩, ⟨.polynomial 60, [85, 74, 11, 80, 41], ⟨149, true, (2699/15625)⟩⟩, ⟨.polynomial 15, [86, 71, 82, 11, 55], ⟨147, true, (76977/500000)⟩⟩, ⟨.polynomial 16, [85, 72, 83, 11, 56], ⟨157, true, (146311/1000000)⟩⟩, ⟨.polynomial 61, [77, 99, 2, 98, 81, 96, 45], ⟨79, true, (109027/1000000)⟩⟩, ⟨.polynomial 62, [87, 90, 78, 39, 5, 4, 57], ⟨257, true, (34309/250000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (34309/250000)⟩, ⟨79, true, (109027/1000000)⟩, ⟨157, true, (146311/1000000)⟩, ⟨147, true, (76977/500000)⟩, ⟨149, true, (2699/15625)⟩, ⟨127, true, (4061/40000)⟩, ⟨359, true, (25787/100000)⟩, ⟨259, true, (52817/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [53, 87, 93, 103, 102, 13, 62], ⟨26, true, (122403/500000)⟩⟩, ⟨.polynomial 24, [94, 44, 83, 14, 22, 88, 63], ⟨267, true, (20047/125000)⟩⟩, ⟨.polynomial 25, [81, 11, 6, 89, 85, 20, 49], ⟨369, true, (180257/1000000)⟩⟩, ⟨.polynomial 26, [16, 13, 90, 97, 28, 88, 64], ⟨256, true, (8291/62500)⟩⟩, ⟨.polynomial 30, [109, 32, 17, 5, 107, 95, 76], ⟨379, true, (122153/1000000)⟩⟩, ⟨.polynomial 31, [4, 107, 98], ⟨24, true, (215403/500000)⟩⟩, ⟨.polynomial 33, [107, 104, 9], ⟨14, true, (169977/500000)⟩⟩, ⟨.polynomial 35, [100, 3, 18], ⟨245, true, (319131/1000000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (319131/1000000)⟩, ⟨14, true, (169977/500000)⟩, ⟨24, true, (215403/500000)⟩, ⟨379, true, (122153/1000000)⟩, ⟨256, true, (8291/62500)⟩, ⟨369, true, (180257/1000000)⟩, ⟨267, true, (20047/125000)⟩, ⟨26, true, (122403/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨245, true, (319131/1000000)⟩, ⟨14, true, (169977/500000)⟩, ⟨24, true, (215403/500000)⟩, ⟨379, true, (122153/1000000)⟩, ⟨256, true, (8291/62500)⟩, ⟨369, true, (180257/1000000)⟩, ⟨267, true, (20047/125000)⟩, ⟨26, true, (122403/500000)⟩, ⟨257, true, (34309/250000)⟩, ⟨79, true, (109027/1000000)⟩, ⟨157, true, (146311/1000000)⟩, ⟨147, true, (76977/500000)⟩, ⟨127, true, (4061/40000)⟩, ⟨359, true, (25787/100000)⟩, ⟨259, true, (52817/250000)⟩, ⟨59, true, (29719/200000)⟩, ⟨346, true, (48601/500000)⟩, ⟨146, true, (17997/125000)⟩, ⟨456, true, (3739/40000)⟩, ⟨234, true, (122633/1000000)⟩, ⟨235, true, (85063/500000)⟩, ⟨138, true, (359231/1000000)⟩, ⟨136, true, (161583/500000)⟩, ⟨358, true, (306749/1000000)⟩, ⟨56, true, (65381/200000)⟩, ⟨45, true, (71519/200000)⟩, ⟨236, true, (21347/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨27, true, (128757/1000000)⟩, ⟨367, true, (68583/500000)⟩, ⟨578, false, (586957/1000000)⟩, ⟨179, true, (7433/62500)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 30, 32, 33, 35, 41, 43, 47, 52, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [65, 6, 56], ⟨247, true, (43297/125000)⟩⟩, ⟨.polynomial 63, [13, 7, 52], ⟨126, true, (354901/1000000)⟩⟩, ⟨.polynomial 64, [14, 66, 33], ⟨129, true, (313453/1000000)⟩⟩, ⟨.polynomial 37, [19, 63, 21], ⟨345, true, (283677/1000000)⟩⟩, ⟨.polynomial 39, [20, 33, 60], ⟨347, true, (40921/125000)⟩⟩, ⟨.polynomial 42, [22, 60, 55], ⟨148, true, (41247/125000)⟩⟩, ⟨.polynomial 65, [8, 48], ⟨28, true, (157429/1000000)⟩⟩, ⟨.polynomial 45, [26], ⟨123, true, (122633/1000000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (122633/1000000)⟩, ⟨28, true, (157429/1000000)⟩, ⟨148, true, (41247/125000)⟩, ⟨347, true, (40921/125000)⟩, ⟨345, true, (283677/1000000)⟩, ⟨129, true, (313453/1000000)⟩, ⟨126, true, (354901/1000000)⟩, ⟨247, true, (43297/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [4], ⟨135, false, (716323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [56, 74, 83, 16, 34, 9], ⟨456, true, (18867/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 75, 84, 17, 11, 76], ⟨146, true, (36033/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [58, 76, 85, 18, 26, 25, 68], ⟨569, true, (29309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [58, 20, 84, 40, 81, 9, 65], ⟨179, true, (123731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [58, 77, 22, 41, 88, 33, 26], ⟨357, true, (32467/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 78, 23, 42, 39, 14, 71], ⟨457, true, (92401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [60, 79, 24, 43, 39, 19, 3], ⟨567, true, (156707/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (156707/1000000)⟩, ⟨457, true, (92401/500000)⟩, ⟨357, true, (32467/125000)⟩, ⟨179, true, (123731/1000000)⟩, ⟨569, true, (29309/250000)⟩, ⟨146, true, (36033/250000)⟩, ⟨456, true, (18867/200000)⟩, ⟨135, false, (716323/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [59, 1, 88, 89, 93, 35, 36], ⟨237, true, (27261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 7, 21, 82, 84, 79, 40], ⟨368, true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 7, 16, 83, 37, 81], ⟨346, true, (12153/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 30, 31, 18, 86, 81, 40], ⟨378, true, (3157/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 7, 84, 32, 46, 42, 25], ⟨367, true, (78859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [57, 11, 81, 2, 4, 20, 29], ⟨267, true, (6647/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [57, 33, 81, 17, 14, 88], ⟨127, true, (102009/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 34, 82, 18, 36, 80, 76], ⟨579, true, (124037/1000000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (124037/1000000)⟩, ⟨127, true, (102009/1000000)⟩, ⟨267, true, (6647/40000)⟩, ⟨367, true, (78859/500000)⟩, ⟨378, true, (3157/15625)⟩, ⟨346, true, (12153/125000)⟩, ⟨368, true, (124889/1000000)⟩, ⟨237, true, (27261/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [51, 80, 3, 5, 85, 82, 34], ⟨156, true, (113201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [52, 81, 4, 6, 38, 82, 1], ⟨569, true, (25181/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [17, 36, 85, 12, 62, 58], ⟨457, false, (331399/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [61, 79, 9, 87, 18, 60], ⟨136, false, (108377/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 79, 7, 87, 41, 81, 2], ⟨579, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [62, 78, 9, 88, 92, 23], ⟨147, true, (154089/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [60, 78, 82, 14, 50, 13, 97], ⟨236, true, (53881/500000)⟩⟩, ⟨.polynomial 1, [104, 103, 16], ⟨45, true, (185401/500000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (185401/500000)⟩, ⟨236, true, (53881/500000)⟩, ⟨147, true, (154089/1000000)⟩, ⟨579, true, (63471/500000)⟩, ⟨136, false, (108377/200000)⟩, ⟨457, false, (331399/1000000)⟩, ⟨569, true, (25181/200000)⟩, ⟨156, true, (113201/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨45, true, (185401/500000)⟩, ⟨236, true, (53881/500000)⟩, ⟨147, true, (154089/1000000)⟩, ⟨579, true, (63471/500000)⟩, ⟨457, false, (331399/1000000)⟩, ⟨569, true, (25181/200000)⟩, ⟨156, true, (113201/500000)⟩, ⟨127, true, (102009/1000000)⟩, ⟨267, true, (6647/40000)⟩, ⟨367, true, (78859/500000)⟩, ⟨378, true, (3157/15625)⟩, ⟨346, true, (12153/125000)⟩, ⟨368, true, (124889/1000000)⟩, ⟨567, true, (156707/1000000)⟩, ⟨357, true, (32467/125000)⟩, ⟨179, true, (123731/1000000)⟩, ⟨146, true, (36033/250000)⟩, ⟨456, true, (18867/200000)⟩, ⟨135, false, (716323/1000000)⟩, ⟨123, true, (122633/1000000)⟩, ⟨28, true, (157429/1000000)⟩, ⟨24, true, (215403/500000)⟩, ⟨379, true, (122153/1000000)⟩, ⟨256, true, (8291/62500)⟩, ⟨257, true, (34309/250000)⟩, ⟨157, true, (146311/1000000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨578, false, (586957/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 25, 34, 35, 36, 40, 42, 59, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [69, 66, 2], ⟨14, true, (340089/1000000)⟩⟩, ⟨.polynomial 49, [69, 65, 14], ⟨56, true, (342707/1000000)⟩⟩, ⟨.polynomial 66, [63, 25, 19], ⟨245, true, (319991/1000000)⟩⟩, ⟨.polynomial 50, [64, 11, 55], ⟨247, true, (14087/40000)⟩⟩, ⟨.polynomial 67, [28, 11, 29], ⟨125, true, (96389/250000)⟩⟩, ⟨.polynomial 51, [16, 61, 22], ⟨345, true, (284559/1000000)⟩⟩, ⟨.polynomial 52, [62, 18, 54], ⟨358, true, (310889/1000000)⟩⟩, ⟨.polynomial 53, [62, 16, 54], ⟨136, true, (171859/500000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (171859/500000)⟩, ⟨358, true, (310889/1000000)⟩, ⟨345, true, (284559/1000000)⟩, ⟨125, true, (96389/250000)⟩, ⟨247, true, (14087/40000)⟩, ⟨245, true, (319991/1000000)⟩, ⟨56, true, (342707/1000000)⟩, ⟨14, true, (340089/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [63, 18, 53], ⟨138, true, (24253/62500)⟩⟩, ⟨.polynomial 55, [64, 31, 24], ⟨139, true, (84721/250000)⟩⟩, ⟨.polynomial 56, [26, 61, 56], ⟨148, true, (82533/250000)⟩⟩, ⟨.polynomial 2, [17, 59, 57], ⟨158, true, (206201/500000)⟩⟩, ⟨.polynomial 68, [25, 60, 56], ⟨578, true, (342707/1000000)⟩⟩, ⟨.polynomial 6, [86, 6, 84, 76, 53], ⟨235, true, (85467/500000)⟩⟩, ⟨.polynomial 7, [33, 72, 77, 73, 43], ⟨234, true, (15361/125000)⟩⟩, ⟨.polynomial 57, [15, 76, 85, 12, 58], ⟨456, true, (12037/125000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (12037/125000)⟩, ⟨234, true, (15361/125000)⟩, ⟨235, true, (85467/500000)⟩, ⟨578, true, (342707/1000000)⟩, ⟨158, true, (206201/500000)⟩, ⟨148, true, (82533/250000)⟩, ⟨139, true, (84721/250000)⟩, ⟨138, true, (24253/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [15, 77, 86, 78, 59], ⟨146, true, (144151/1000000)⟩⟩, ⟨.polynomial 9, [2, 0, 78, 76, 51], ⟨346, true, (9727/100000)⟩⟩, ⟨.polynomial 12, [15, 67, 13, 71, 46], ⟨259, true, (21443/100000)⟩⟩, ⟨.polynomial 13, [13, 68, 76, 72, 47], ⟨359, true, (258409/1000000)⟩⟩, ⟨.polynomial 59, [39, 22, 82, 75, 51], ⟨127, true, (102029/1000000)⟩⟩, ⟨.polynomial 60, [80, 70, 11, 75, 39], ⟨149, true, (11019/62500)⟩⟩, ⟨.polynomial 15, [81, 67, 77, 11, 51], ⟨147, true, (2408/15625)⟩⟩, ⟨.polynomial 16, [80, 68, 78, 11, 52], ⟨157, true, (9199/62500)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (9199/62500)⟩, ⟨147, true, (2408/15625)⟩, ⟨149, true, (11019/62500)⟩, ⟨127, true, (102029/1000000)⟩, ⟨359, true, (258409/1000000)⟩, ⟨259, true, (21443/100000)⟩, ⟨346, true, (9727/100000)⟩, ⟨146, true, (144151/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [93, 48, 92, 20, 28], ⟨27, true, (68671/500000)⟩⟩, ⟨.polynomial 70, [94, 12, 93, 75, 29], ⟨78, true, (43617/250000)⟩⟩, ⟨.polynomial 61, [75, 95, 4, 94, 79, 92, 54], ⟨79, true, (3441/31250)⟩⟩, ⟨.polynomial 71, [30, 47, 87, 94, 8, 1, 63], ⟨257, true, (35481/250000)⟩⟩, ⟨.polynomial 21, [49, 84, 89, 99, 98, 14, 60], ⟨26, true, (49997/200000)⟩⟩, ⟨.polynomial 24, [90, 43, 81, 15, 25, 85, 61], ⟨267, true, (10477/62500)⟩⟩, ⟨.polynomial 25, [79, 12, 8, 86, 83, 22, 58], ⟨369, true, (23451/125000)⟩⟩, ⟨.polynomial 26, [17, 14, 87, 93, 32, 85, 62], ⟨256, true, (133063/1000000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (133063/1000000)⟩, ⟨369, true, (23451/125000)⟩, ⟨267, true, (10477/62500)⟩, ⟨26, true, (49997/200000)⟩, ⟨257, true, (35481/250000)⟩, ⟨79, true, (3441/31250)⟩, ⟨78, true, (43617/250000)⟩, ⟨27, true, (68671/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨256, true, (133063/1000000)⟩, ⟨369, true, (23451/125000)⟩, ⟨267, true, (10477/62500)⟩, ⟨26, true, (49997/200000)⟩, ⟨257, true, (35481/250000)⟩, ⟨79, true, (3441/31250)⟩, ⟨27, true, (68671/500000)⟩, ⟨157, true, (9199/62500)⟩, ⟨147, true, (2408/15625)⟩, ⟨127, true, (102029/1000000)⟩, ⟨359, true, (258409/1000000)⟩, ⟨346, true, (9727/100000)⟩, ⟨146, true, (144151/1000000)⟩, ⟨456, true, (12037/125000)⟩, ⟨234, true, (15361/125000)⟩, ⟨235, true, (85467/500000)⟩, ⟨138, true, (24253/62500)⟩, ⟨136, true, (171859/500000)⟩, ⟨358, true, (310889/1000000)⟩, ⟨56, true, (342707/1000000)⟩, ⟨45, true, (185401/500000)⟩, ⟨236, true, (53881/500000)⟩, ⟨579, true, (63471/500000)⟩, ⟨569, true, (25181/200000)⟩, ⟨367, true, (78859/500000)⟩, ⟨179, true, (123731/1000000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨578, false, (586957/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨245, false, (12467172567/20000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 23, 24, 25, 30, 32, 33, 35, 37, 41, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [73, 22, 15, 5, 71, 60, 42], ⟨379, true, (31191/250000)⟩⟩, ⟨.polynomial 31, [4, 71, 62], ⟨24, true, (87197/200000)⟩⟩, ⟨.polynomial 33, [71, 68, 10], ⟨14, true, (21257/62500)⟩⟩, ⟨.polynomial 35, [64, 3, 16], ⟨245, true, (322359/1000000)⟩⟩, ⟨.polynomial 36, [65, 6, 56], ⟨247, true, (11051/31250)⟩⟩, ⟨.polynomial 63, [14, 7, 52], ⟨126, true, (362661/1000000)⟩⟩, ⟨.polynomial 64, [15, 66, 31], ⟨129, true, (7969/25000)⟩⟩, ⟨.polynomial 37, [18, 63, 20], ⟨345, true, (143283/500000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (143283/500000)⟩, ⟨129, true, (7969/25000)⟩, ⟨126, true, (362661/1000000)⟩, ⟨247, true, (11051/31250)⟩, ⟨245, true, (322359/1000000)⟩, ⟨14, true, (21257/62500)⟩, ⟨24, true, (87197/200000)⟩, ⟨379, true, (31191/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [19, 32, 60], ⟨347, true, (86997/250000)⟩⟩, ⟨.polynomial 42, [21, 60, 55], ⟨148, true, (330151/1000000)⟩⟩, ⟨.polynomial 65, [8, 48], ⟨28, true, (159321/1000000)⟩⟩, ⟨.polynomial 45, [25], ⟨123, true, (15361/125000)⟩⟩, ⟨.polynomial 47, [4], ⟨135, false, (356717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [56, 74, 83, 16, 33, 9], ⟨456, true, (48313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 75, 84, 17, 11, 76], ⟨146, true, (72077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [57, 19, 83, 21, 80, 8, 64], ⟨179, true, (12447/100000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (12447/100000)⟩, ⟨146, true, (72077/500000)⟩, ⟨456, true, (48313/500000)⟩, ⟨135, false, (356717/500000)⟩, ⟨123, true, (15361/125000)⟩, ⟨28, true, (159321/1000000)⟩, ⟨148, true, (330151/1000000)⟩, ⟨347, true, (86997/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 76, 21, 22, 36, 12, 69], ⟨457, true, (188211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [58, 77, 22, 23, 36, 17, 40], ⟨567, true, (41237/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [57, 1, 86, 87, 91, 32, 33], ⟨237, true, (109203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 5, 19, 80, 82, 77, 37], ⟨368, true, (125507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 5, 14, 81, 34, 79], ⟨346, true, (97271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 29, 30, 16, 84, 79, 37], ⟨378, true, (216383/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [55, 6, 82, 31, 43, 39, 23], ⟨367, true, (163361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [55, 9, 79, 2, 4, 18, 27], ⟨267, true, (168871/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (168871/1000000)⟩, ⟨367, true, (163361/1000000)⟩, ⟨378, true, (216383/1000000)⟩, ⟨346, true, (97271/1000000)⟩, ⟨368, true, (125507/1000000)⟩, ⟨237, true, (109203/1000000)⟩, ⟨567, true, (41237/250000)⟩, ⟨457, true, (188211/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 32, 79, 15, 12, 86], ⟨127, true, (319/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [56, 33, 80, 16, 57, 53], ⟨457, false, (330321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [52, 78, 3, 5, 83, 80, 33], ⟨156, true, (227237/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [53, 79, 4, 6, 37, 80, 49], ⟨569, true, (15813/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [58, 76, 8, 84, 15, 57], ⟨136, false, (540233/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 76, 6, 84, 39, 78, 1], ⟨579, true, (63621/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [59, 75, 8, 85, 89, 20], ⟨147, true, (30823/200000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [58, 75, 79, 13, 46, 12, 94], ⟨236, true, (21583/200000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (21583/200000)⟩, ⟨147, true, (30823/200000)⟩, ⟨579, true, (63621/500000)⟩, ⟨136, false, (540233/1000000)⟩, ⟨569, true, (15813/125000)⟩, ⟨156, true, (227237/1000000)⟩, ⟨457, false, (330321/1000000)⟩, ⟨127, true, (319/3125)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨236, true, (21583/200000)⟩, ⟨147, true, (30823/200000)⟩, ⟨579, true, (63621/500000)⟩, ⟨569, true, (15813/125000)⟩, ⟨156, true, (227237/1000000)⟩, ⟨457, false, (330321/1000000)⟩, ⟨127, true, (319/3125)⟩, ⟨267, true, (168871/1000000)⟩, ⟨367, true, (163361/1000000)⟩, ⟨378, true, (216383/1000000)⟩, ⟨346, true, (97271/1000000)⟩, ⟨368, true, (125507/1000000)⟩, ⟨567, true, (41237/250000)⟩, ⟨457, true, (188211/1000000)⟩, ⟨179, true, (12447/100000)⟩, ⟨146, true, (72077/500000)⟩, ⟨456, true, (48313/500000)⟩, ⟨135, false, (356717/500000)⟩, ⟨123, true, (15361/125000)⟩, ⟨28, true, (159321/1000000)⟩, ⟨24, true, (87197/200000)⟩, ⟨379, true, (31191/250000)⟩, ⟨256, true, (133063/1000000)⟩, ⟨257, true, (35481/250000)⟩, ⟨157, true, (9199/62500)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 30, 31, 32, 36, 39, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [66, 65, 13], ⟨45, true, (374211/1000000)⟩⟩, ⟨.polynomial 48, [67, 64, 2], ⟨14, true, (68023/200000)⟩⟩, ⟨.polynomial 49, [67, 63, 14], ⟨56, true, (87737/250000)⟩⟩, ⟨.polynomial 66, [61, 25, 19], ⟨245, true, (322689/1000000)⟩⟩, ⟨.polynomial 50, [62, 11, 53], ⟨247, true, (354871/1000000)⟩⟩, ⟨.polynomial 67, [28, 11, 29], ⟨125, true, (97797/250000)⟩⟩, ⟨.polynomial 51, [16, 59, 22], ⟨345, true, (286897/1000000)⟩⟩, ⟨.polynomial 52, [60, 18, 52], ⟨358, true, (311507/1000000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (311507/1000000)⟩, ⟨345, true, (286897/1000000)⟩, ⟨125, true, (97797/250000)⟩, ⟨247, true, (354871/1000000)⟩, ⟨245, true, (322689/1000000)⟩, ⟨56, true, (87737/250000)⟩, ⟨14, true, (68023/200000)⟩, ⟨45, true, (374211/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [60, 16, 52], ⟨136, true, (349361/1000000)⟩⟩, ⟨.polynomial 54, [61, 18, 51], ⟨138, true, (402383/1000000)⟩⟩, ⟨.polynomial 55, [62, 31, 24], ⟨139, true, (171117/500000)⟩⟩, ⟨.polynomial 56, [26, 59, 54], ⟨148, true, (165077/500000)⟩⟩, ⟨.polynomial 2, [16, 57, 55], ⟨158, true, (413237/1000000)⟩⟩, ⟨.polynomial 68, [25, 58, 54], ⟨578, true, (87737/250000)⟩⟩, ⟨.polynomial 6, [84, 6, 82, 74, 51], ⟨235, true, (85527/500000)⟩⟩, ⟨.polynomial 7, [33, 70, 75, 71, 42], ⟨234, true, (61463/500000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (61463/500000)⟩, ⟨235, true, (85527/500000)⟩, ⟨578, true, (87737/250000)⟩, ⟨158, true, (413237/1000000)⟩, ⟨148, true, (165077/500000)⟩, ⟨139, true, (171117/500000)⟩, ⟨138, true, (402383/1000000)⟩, ⟨136, true, (349361/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [15, 74, 83, 12, 56], ⟨456, true, (97147/1000000)⟩⟩, ⟨.polynomial 8, [15, 75, 84, 76, 57], ⟨146, true, (28831/200000)⟩⟩, ⟨.polynomial 9, [2, 0, 76, 74, 50], ⟨346, true, (48639/500000)⟩⟩, ⟨.polynomial 12, [15, 65, 13, 69, 45], ⟨259, true, (108481/500000)⟩⟩, ⟨.polynomial 13, [13, 66, 74, 70, 46], ⟨359, true, (259119/1000000)⟩⟩, ⟨.polynomial 59, [39, 22, 80, 73, 50], ⟨127, true, (102081/1000000)⟩⟩, ⟨.polynomial 60, [78, 68, 11, 73, 39], ⟨149, true, (177873/1000000)⟩⟩, ⟨.polynomial 15, [79, 65, 75, 11, 50], ⟨147, true, (38529/250000)⟩⟩]
def state27 : List Endpoint := [⟨147, true, (38529/250000)⟩, ⟨149, true, (177873/1000000)⟩, ⟨127, true, (102081/1000000)⟩, ⟨359, true, (259119/1000000)⟩, ⟨259, true, (108481/500000)⟩, ⟨346, true, (48639/500000)⟩, ⟨146, true, (28831/200000)⟩, ⟨456, true, (97147/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [78, 66, 76, 11, 51], ⟨157, true, (14731/100000)⟩⟩, ⟨.polynomial 69, [91, 48, 90, 20, 30], ⟨27, true, (139869/1000000)⟩⟩, ⟨.polynomial 70, [92, 12, 91, 73, 31], ⟨78, true, (88679/500000)⟩⟩, ⟨.polynomial 61, [73, 93, 4, 92, 77, 90, 53], ⟨79, true, (27647/250000)⟩⟩, ⟨.polynomial 71, [30, 47, 85, 92, 8, 1, 61], ⟨257, true, (143503/1000000)⟩⟩, ⟨.polynomial 21, [49, 82, 87, 97, 96, 14, 59], ⟨26, true, (251119/1000000)⟩⟩, ⟨.polynomial 25, [76, 11, 7, 83, 80, 21, 56], ⟨369, true, (94901/500000)⟩⟩, ⟨.polynomial 26, [16, 13, 84, 90, 31, 82, 60], ⟨256, true, (133119/1000000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (133119/1000000)⟩, ⟨369, true, (94901/500000)⟩, ⟨26, true, (251119/1000000)⟩, ⟨257, true, (143503/1000000)⟩, ⟨79, true, (27647/250000)⟩, ⟨78, true, (88679/500000)⟩, ⟨27, true, (139869/1000000)⟩, ⟨157, true, (14731/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [102, 34, 17, 4, 100, 89, 71], ⟨379, true, (31237/250000)⟩⟩, ⟨.polynomial 31, [3, 100, 91], ⟨24, true, (437119/1000000)⟩⟩, ⟨.polynomial 35, [92, 2, 17], ⟨245, true, (161633/500000)⟩⟩, ⟨.polynomial 63, [13, 42, 79], ⟨126, true, (22747/62500)⟩⟩, ⟨.polynomial 64, [14, 93, 50], ⟨129, true, (319551/1000000)⟩⟩, ⟨.polynomial 37, [18, 90, 20], ⟨345, true, (11497/40000)⟩⟩, ⟨.polynomial 39, [19, 46, 87], ⟨347, true, (353639/1000000)⟩⟩, ⟨.polynomial 72, [56, 67, 29], ⟨158, false, (745361/1000000)⟩⟩]
def state29 : List Endpoint := [⟨158, false, (745361/1000000)⟩, ⟨347, true, (353639/1000000)⟩, ⟨345, true, (11497/40000)⟩, ⟨129, true, (319551/1000000)⟩, ⟨126, true, (22747/62500)⟩, ⟨245, true, (161633/500000)⟩, ⟨24, true, (437119/1000000)⟩, ⟨379, true, (31237/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨158, false, (745361/1000000)⟩, ⟨347, true, (353639/1000000)⟩, ⟨345, true, (11497/40000)⟩, ⟨129, true, (319551/1000000)⟩, ⟨126, true, (22747/62500)⟩, ⟨245, true, (161633/500000)⟩, ⟨24, true, (437119/1000000)⟩, ⟨379, true, (31237/250000)⟩, ⟨256, true, (133119/1000000)⟩, ⟨369, true, (94901/500000)⟩, ⟨26, true, (251119/1000000)⟩, ⟨257, true, (143503/1000000)⟩, ⟨79, true, (27647/250000)⟩, ⟨27, true, (139869/1000000)⟩, ⟨157, true, (14731/100000)⟩, ⟨147, true, (38529/250000)⟩, ⟨127, true, (102081/1000000)⟩, ⟨359, true, (259119/1000000)⟩, ⟨346, true, (48639/500000)⟩, ⟨146, true, (28831/200000)⟩, ⟨234, true, (61463/500000)⟩, ⟨235, true, (85527/500000)⟩, ⟨138, true, (402383/1000000)⟩, ⟨136, true, (349361/1000000)⟩, ⟨247, true, (354871/1000000)⟩, ⟨56, true, (87737/250000)⟩, ⟨45, true, (374211/1000000)⟩, ⟨236, true, (21583/200000)⟩, ⟨579, true, (63621/500000)⟩, ⟨569, true, (15813/125000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 24, 25, 30, 31, 35, 37, 39, 40, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [6, 40], ⟨28, true, (19967/125000)⟩⟩, ⟨.polynomial 45, [21], ⟨123, true, (61463/500000)⟩⟩, ⟨.polynomial 47, [4], ⟨135, false, (28503/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [48, 66, 75, 13, 29, 8], ⟨456, true, (97227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [48, 15, 74, 17, 71, 7, 55], ⟨179, true, (124581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [48, 67, 17, 18, 78, 26, 22], ⟨357, true, (262403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [49, 68, 18, 19, 32, 11, 61], ⟨457, true, (23649/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [50, 69, 19, 20, 32, 15, 36], ⟨567, true, (83383/500000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (83383/500000)⟩, ⟨457, true, (23649/125000)⟩, ⟨357, true, (262403/1000000)⟩, ⟨179, true, (124581/1000000)⟩, ⟨456, true, (97227/1000000)⟩, ⟨135, false, (28503/40000)⟩, ⟨123, true, (61463/500000)⟩, ⟨28, true, (19967/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [49, 1, 78, 79, 83, 28, 29], ⟨237, true, (109227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 28, 13, 72, 74, 69, 31], ⟨368, true, (7939/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 25, 26, 34, 75, 70, 32], ⟨378, true, (222831/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [47, 6, 73, 27, 38, 34, 20], ⟨367, true, (3297/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [47, 8, 70, 30, 3, 36, 23], ⟨267, true, (5297/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 28, 70, 14, 11, 77], ⟨127, true, (12761/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [48, 29, 71, 15, 49, 45], ⟨457, false, (65887/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [45, 69, 3, 33, 74, 71, 29], ⟨156, true, (113699/500000)⟩⟩]
def state31 : List Endpoint := [⟨156, true, (113699/500000)⟩, ⟨457, false, (65887/200000)⟩, ⟨127, true, (12761/125000)⟩, ⟨267, true, (5297/31250)⟩, ⟨367, true, (3297/20000)⟩, ⟨378, true, (222831/1000000)⟩, ⟨368, true, (7939/62500)⟩, ⟨237, true, (109227/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [46, 70, 4, 34, 33, 71, 44], ⟨569, true, (5067/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [14, 31, 74, 11, 50, 17], ⟨578, false, (583779/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [51, 68, 8, 76, 15, 50], ⟨136, false, (269871/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 68, 7, 76, 36, 70, 2], ⟨579, true, (5097/40000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 66, 70, 12, 41, 11, 85], ⟨236, true, (108019/1000000)⟩⟩, ⟨.polynomial 1, [92, 91, 14], ⟨45, true, (46899/125000)⟩⟩, ⟨.polynomial 49, [92, 88, 14], ⟨56, true, (176383/500000)⟩⟩, ⟨.polynomial 66, [86, 31, 19], ⟨245, true, (161673/500000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (161673/500000)⟩, ⟨56, true, (176383/500000)⟩, ⟨45, true, (46899/125000)⟩, ⟨236, true, (108019/1000000)⟩, ⟨579, true, (5097/40000)⟩, ⟨136, false, (269871/500000)⟩, ⟨578, false, (583779/1000000)⟩, ⟨569, true, (5067/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [87, 11, 78], ⟨247, true, (22219/62500)⟩⟩, ⟨.polynomial 67, [36, 11, 39], ⟨125, true, (392901/1000000)⟩⟩, ⟨.polynomial 73, [12, 13, 75], ⟨126, true, (22787/62500)⟩⟩, ⟨.polynomial 74, [13, 89, 22], ⟨129, true, (319669/1000000)⟩⟩, ⟨.polynomial 51, [46, 86, 24], ⟨345, true, (57501/200000)⟩⟩, ⟨.polynomial 52, [87, 19, 79], ⟨358, true, (4891/15625)⟩⟩, ⟨.polynomial 53, [87, 18, 79], ⟨136, true, (7017/20000)⟩⟩, ⟨.polynomial 54, [88, 20, 78], ⟨138, true, (408831/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (408831/1000000)⟩, ⟨136, true, (7017/20000)⟩, ⟨358, true, (4891/15625)⟩, ⟨345, true, (57501/200000)⟩, ⟨129, true, (319669/1000000)⟩, ⟨126, true, (22787/62500)⟩, ⟨125, true, (392901/1000000)⟩, ⟨247, true, (22219/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨138, true, (408831/1000000)⟩, ⟨136, true, (7017/20000)⟩, ⟨358, true, (4891/15625)⟩, ⟨345, true, (57501/200000)⟩, ⟨129, true, (319669/1000000)⟩, ⟨126, true, (22787/62500)⟩, ⟨125, true, (392901/1000000)⟩, ⟨247, true, (22219/62500)⟩, ⟨245, true, (161673/500000)⟩, ⟨56, true, (176383/500000)⟩, ⟨45, true, (46899/125000)⟩, ⟨236, true, (108019/1000000)⟩, ⟨579, true, (5097/40000)⟩, ⟨569, true, (5067/40000)⟩, ⟨156, true, (113699/500000)⟩, ⟨457, false, (65887/200000)⟩, ⟨127, true, (12761/125000)⟩, ⟨367, true, (3297/20000)⟩, ⟨567, true, (83383/500000)⟩, ⟨179, true, (124581/1000000)⟩, ⟨135, false, (28503/40000)⟩, ⟨123, true, (61463/500000)⟩, ⟨28, true, (19967/125000)⟩, ⟨24, true, (437119/1000000)⟩, ⟨379, true, (31237/250000)⟩, ⟨257, true, (143503/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨45, false, (61883138091/100000000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 24, 27, 29, 30, 31, 38, 39, 43, 47, 51, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 55, [55, 24, 19], ⟨139, true, (342529/1000000)⟩⟩, ⟨.polynomial 2, [15, 49, 47], ⟨158, true, (206699/500000)⟩⟩, ⟨.polynomial 68, [20, 50, 46], ⟨578, true, (176383/500000)⟩⟩, ⟨.polynomial 6, [76, 5, 74, 66, 43], ⟨235, true, (3427/20000)⟩⟩, ⟨.polynomial 7, [25, 62, 67, 63, 34], ⟨234, true, (30733/250000)⟩⟩, ⟨.polynomial 57, [15, 66, 75, 13, 48], ⟨456, true, (779/8000)⟩⟩, ⟨.polynomial 9, [1, 33, 67, 65, 41], ⟨346, true, (97279/1000000)⟩⟩, ⟨.polynomial 12, [15, 56, 13, 60, 36], ⟨259, true, (108841/500000)⟩⟩]
def state34 : List Endpoint := [⟨259, true, (108841/500000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨456, true, (779/8000)⟩, ⟨234, true, (30733/250000)⟩, ⟨235, true, (3427/20000)⟩, ⟨578, true, (176383/500000)⟩, ⟨158, true, (206699/500000)⟩, ⟨139, true, (342529/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [11, 57, 65, 61, 37], ⟨359, true, (32413/125000)⟩⟩, ⟨.polynomial 60, [68, 58, 8, 63, 29], ⟨149, true, (178163/1000000)⟩⟩, ⟨.polynomial 16, [67, 55, 65, 8, 40], ⟨157, true, (73667/500000)⟩⟩, ⟨.polynomial 69, [80, 36, 79, 18, 26], ⟨27, true, (14087/100000)⟩⟩, ⟨.polynomial 70, [81, 9, 80, 62, 27], ⟨78, true, (44587/250000)⟩⟩, ⟨.polynomial 61, [62, 82, 3, 81, 66, 79, 42], ⟨79, true, (27669/250000)⟩⟩, ⟨.polynomial 71, [26, 36, 74, 81, 6, 1, 50], ⟨257, true, (71999/500000)⟩⟩, ⟨.polynomial 21, [38, 71, 76, 86, 85, 11, 48], ⟨26, true, (10057/40000)⟩⟩]
def state35 : List Endpoint := [⟨26, true, (10057/40000)⟩, ⟨257, true, (71999/500000)⟩, ⟨79, true, (27669/250000)⟩, ⟨78, true, (44587/250000)⟩, ⟨27, true, (14087/100000)⟩, ⟨157, true, (73667/500000)⟩, ⟨149, true, (178163/1000000)⟩, ⟨359, true, (32413/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 25, [65, 9, 6, 72, 69, 17, 45], ⟨369, true, (190343/1000000)⟩⟩, ⟨.polynomial 26, [13, 44, 73, 79, 28, 71, 49], ⟨256, true, (26639/200000)⟩⟩, ⟨.polynomial 30, [91, 30, 14, 4, 89, 78, 60], ⟨379, true, (25009/200000)⟩⟩, ⟨.polynomial 31, [3, 89, 80], ⟨24, true, (17497/40000)⟩⟩, ⟨.polynomial 35, [81, 2, 14], ⟨245, true, (32357/100000)⟩⟩, ⟨.polynomial 37, [14, 77, 15], ⟨345, true, (143827/500000)⟩⟩, ⟨.polynomial 39, [15, 39, 74], ⟨347, true, (355129/1000000)⟩⟩, ⟨.polynomial 72, [43, 54, 23], ⟨158, false, (369027/500000)⟩⟩]
def state36 : List Endpoint := [⟨158, false, (369027/500000)⟩, ⟨347, true, (355129/1000000)⟩, ⟨345, true, (143827/500000)⟩, ⟨245, true, (32357/100000)⟩, ⟨24, true, (17497/40000)⟩, ⟨379, true, (25009/200000)⟩, ⟨256, true, (26639/200000)⟩, ⟨369, true, (190343/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [4, 62], ⟨28, true, (159847/1000000)⟩⟩, ⟨.polynomial 45, [20], ⟨123, true, (30733/250000)⟩⟩, ⟨.polynomial 47, [4], ⟨135, false, (356173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 88, 97, 11, 37, 6], ⟨456, true, (97407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [70, 13, 96, 16, 93, 32, 77], ⟨179, true, (124597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [70, 89, 15, 17, 100, 25, 20], ⟨357, true, (262783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [71, 90, 16, 18, 40, 9, 83], ⟨457, true, (189463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [72, 91, 17, 19, 40, 13, 44], ⟨567, true, (41801/250000)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (41801/250000)⟩, ⟨457, true, (189463/1000000)⟩, ⟨357, true, (262783/1000000)⟩, ⟨179, true, (124597/1000000)⟩, ⟨456, true, (97407/1000000)⟩, ⟨135, false, (356173/500000)⟩, ⟨123, true, (30733/250000)⟩, ⟨28, true, (159847/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [71, 1, 100, 101, 105, 27, 28], ⟨237, true, (13659/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 60, 38, 94, 96, 91, 33], ⟨368, true, (127733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 60, 50, 41, 97, 92, 34], ⟨378, true, (225773/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [69, 6, 95, 51, 46, 36, 18], ⟨367, true, (6611/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [69, 8, 92, 29, 3, 43, 21], ⟨267, true, (10611/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [69, 63, 92, 14, 11, 99], ⟨127, true, (102089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [70, 64, 93, 15, 71, 67], ⟨457, false, (329201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [67, 91, 3, 32, 96, 93, 28], ⟨156, true, (113719/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (113719/500000)⟩, ⟨457, false, (329201/1000000)⟩, ⟨127, true, (102089/1000000)⟩, ⟨267, true, (10611/62500)⟩, ⟨367, true, (6611/40000)⟩, ⟨378, true, (225773/1000000)⟩, ⟨368, true, (127733/1000000)⟩, ⟨237, true, (13659/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨156, true, (113719/500000)⟩, ⟨457, false, (329201/1000000)⟩, ⟨127, true, (102089/1000000)⟩, ⟨267, true, (10611/62500)⟩, ⟨367, true, (6611/40000)⟩, ⟨378, true, (225773/1000000)⟩, ⟨368, true, (127733/1000000)⟩, ⟨237, true, (13659/125000)⟩, ⟨567, true, (41801/250000)⟩, ⟨457, true, (189463/1000000)⟩, ⟨357, true, (262783/1000000)⟩, ⟨179, true, (124597/1000000)⟩, ⟨456, true, (97407/1000000)⟩, ⟨135, false, (356173/500000)⟩, ⟨123, true, (30733/250000)⟩, ⟨28, true, (159847/1000000)⟩, ⟨158, false, (369027/500000)⟩, ⟨24, true, (17497/40000)⟩, ⟨379, true, (25009/200000)⟩, ⟨256, true, (26639/200000)⟩, ⟨257, true, (71999/500000)⟩, ⟨157, true, (73667/500000)⟩, ⟨359, true, (32413/125000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨235, true, (3427/20000)⟩, ⟨579, true, (5097/40000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 25, 29, 31, 33, 36, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [28, 51, 4, 23, 22, 52, 25], ⟨569, true, (63369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [14, 22, 55, 11, 32, 17], ⟨578, false, (4631/8000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [33, 49, 8, 57, 15, 32], ⟨136, false, (539611/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 49, 7, 57, 25, 51, 2], ⟨579, true, (31869/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 47, 51, 12, 28, 11, 66], ⟨236, true, (108201/1000000)⟩⟩, ⟨.polynomial 1, [73, 72, 14], ⟨45, true, (375463/1000000)⟩⟩, ⟨.polynomial 49, [73, 69, 14], ⟨56, true, (88301/250000)⟩⟩, ⟨.polynomial 66, [67, 26, 19], ⟨245, true, (161801/500000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (161801/500000)⟩, ⟨56, true, (88301/250000)⟩, ⟨45, true, (375463/1000000)⟩, ⟨236, true, (108201/1000000)⟩, ⟨579, true, (31869/250000)⟩, ⟨136, false, (539611/1000000)⟩, ⟨578, false, (4631/8000)⟩, ⟨569, true, (63369/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [68, 11, 59], ⟨247, true, (5559/15625)⟩⟩, ⟨.polynomial 67, [29, 11, 30], ⟨125, true, (393421/1000000)⟩⟩, ⟨.polynomial 73, [12, 13, 56], ⟨126, true, (72973/200000)⟩⟩, ⟨.polynomial 74, [13, 70, 22], ⟨129, true, (159843/500000)⟩⟩, ⟨.polynomial 51, [35, 67, 24], ⟨345, true, (143843/500000)⟩⟩, ⟨.polynomial 75, [36, 17, 64], ⟨347, true, (177777/500000)⟩⟩, ⟨.polynomial 52, [69, 20, 61], ⟨358, true, (313733/1000000)⟩⟩, ⟨.polynomial 53, [69, 19, 61], ⟨136, true, (14051/40000)⟩⟩]
def state40 : List Endpoint := [⟨136, true, (14051/40000)⟩, ⟨358, true, (313733/1000000)⟩, ⟨347, true, (177777/500000)⟩, ⟨345, true, (143843/500000)⟩, ⟨129, true, (159843/500000)⟩, ⟨126, true, (72973/200000)⟩, ⟨125, true, (393421/1000000)⟩, ⟨247, true, (5559/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 54, [70, 21, 60], ⟨138, true, (411773/1000000)⟩⟩, ⟨.polynomial 55, [71, 35, 28], ⟨139, true, (171321/500000)⟩⟩, ⟨.polynomial 2, [18, 65, 63], ⟨158, true, (206719/500000)⟩⟩, ⟨.polynomial 68, [27, 66, 62], ⟨578, true, (88301/250000)⟩⟩, ⟨.polynomial 6, [92, 5, 90, 82, 59], ⟨235, true, (5359/31250)⟩⟩, ⟨.polynomial 7, [35, 78, 83, 79, 51], ⟨234, true, (122933/1000000)⟩⟩, ⟨.polynomial 57, [16, 82, 91, 14, 64], ⟨456, true, (97449/1000000)⟩⟩, ⟨.polynomial 12, [15, 71, 13, 75, 52], ⟨259, true, (108959/500000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (108959/500000)⟩, ⟨456, true, (97449/1000000)⟩, ⟨234, true, (122933/1000000)⟩, ⟨235, true, (5359/31250)⟩, ⟨578, true, (88301/250000)⟩, ⟨158, true, (206719/500000)⟩, ⟨139, true, (171321/500000)⟩, ⟨138, true, (411773/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 13, [11, 72, 80, 76, 53], ⟨359, true, (259359/1000000)⟩⟩, ⟨.polynomial 60, [83, 73, 7, 78, 38], ⟨149, true, (713/4000)⟩⟩, ⟨.polynomial 16, [82, 70, 80, 7, 56], ⟨157, true, (7367/50000)⟩⟩, ⟨.polynomial 69, [95, 47, 94, 18, 28], ⟨27, true, (141187/1000000)⟩⟩, ⟨.polynomial 70, [96, 8, 95, 77, 29], ⟨78, true, (178599/1000000)⟩⟩, ⟨.polynomial 61, [77, 97, 3, 96, 81, 94, 58], ⟨79, true, (110703/1000000)⟩⟩, ⟨.polynomial 71, [26, 45, 89, 96, 6, 1, 66], ⟨257, true, (144137/1000000)⟩⟩, ⟨.polynomial 21, [48, 86, 91, 101, 100, 10, 64], ⟨26, true, (786/3125)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (786/3125)⟩, ⟨257, true, (144137/1000000)⟩, ⟨79, true, (110703/1000000)⟩, ⟨78, true, (178599/1000000)⟩, ⟨27, true, (141187/1000000)⟩, ⟨157, true, (7367/50000)⟩, ⟨149, true, (713/4000)⟩, ⟨359, true, (259359/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨26, true, (786/3125)⟩, ⟨257, true, (144137/1000000)⟩, ⟨79, true, (110703/1000000)⟩, ⟨78, true, (178599/1000000)⟩, ⟨27, true, (141187/1000000)⟩, ⟨157, true, (7367/50000)⟩, ⟨149, true, (713/4000)⟩, ⟨359, true, (259359/1000000)⟩, ⟨456, true, (97449/1000000)⟩, ⟨234, true, (122933/1000000)⟩, ⟨235, true, (5359/31250)⟩, ⟨578, true, (88301/250000)⟩, ⟨138, true, (411773/1000000)⟩, ⟨136, true, (14051/40000)⟩, ⟨347, true, (177777/500000)⟩, ⟨129, true, (159843/500000)⟩, ⟨126, true, (72973/200000)⟩, ⟨247, true, (5559/15625)⟩, ⟨56, true, (88301/250000)⟩, ⟨45, true, (375463/1000000)⟩, ⟨236, true, (108201/1000000)⟩, ⟨579, true, (31869/250000)⟩, ⟨569, true, (63369/500000)⟩, ⟨127, true, (102089/1000000)⟩, ⟨135, false, (356173/500000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 18, 20, 21, 23, 25, 26, 27, 28, 31, 34, 45, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [48, 25, 6, 55, 52, 13, 29], ⟨369, true, (190499/1000000)⟩⟩, ⟨.polynomial 26, [11, 28, 56, 62, 21, 54, 33], ⟨256, true, (6663/50000)⟩⟩, ⟨.polynomial 30, [74, 23, 12, 4, 72, 61, 43], ⟨379, true, (62541/500000)⟩⟩, ⟨.polynomial 31, [3, 72, 63], ⟨24, true, (5469/12500)⟩⟩, ⟨.polynomial 35, [64, 2, 12], ⟨245, true, (323709/1000000)⟩⟩, ⟨.polynomial 37, [30, 60, 13], ⟨345, true, (17983/62500)⟩⟩, ⟨.polynomial 72, [30, 37, 18], ⟨158, false, (734883/1000000)⟩⟩, ⟨.polynomial 65, [3, 45], ⟨28, true, (79941/500000)⟩⟩]
def state43 : List Endpoint := [⟨28, true, (79941/500000)⟩, ⟨158, false, (734883/1000000)⟩, ⟨345, true, (17983/62500)⟩, ⟨245, true, (323709/1000000)⟩, ⟨24, true, (5469/12500)⟩, ⟨379, true, (62541/500000)⟩, ⟨256, true, (6663/50000)⟩, ⟨369, true, (190499/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [17], ⟨123, true, (122933/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨135, false, (44517/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [52, 70, 79, 10, 29, 5], ⟨456, true, (12183/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [52, 12, 78, 15, 75, 26, 59], ⟨179, true, (124599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [52, 71, 14, 16, 82, 22, 19], ⟨357, true, (262927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 72, 15, 17, 32, 8, 65], ⟨457, true, (3791/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 73, 16, 18, 32, 12, 36], ⟨567, true, (41833/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 26, 18, 82, 87, 25, 77], ⟨237, true, (21863/200000)⟩⟩]
def state44 : List Endpoint := [⟨237, true, (21863/200000)⟩, ⟨567, true, (41833/250000)⟩, ⟨457, true, (3791/20000)⟩, ⟨357, true, (262927/1000000)⟩, ⟨179, true, (124599/1000000)⟩, ⟨456, true, (12183/125000)⟩, ⟨135, false, (44517/62500)⟩, ⟨123, true, (122933/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 43, 32, 76, 78, 73, 28], ⟨368, true, (128057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 43, 40, 34, 79, 74, 29], ⟨378, true, (227113/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [52, 6, 77, 41, 38, 31, 17], ⟨367, true, (82747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 8, 74, 44, 3, 36, 20], ⟨267, true, (169889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 46, 74, 34, 11, 81], ⟨127, true, (10209/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [53, 47, 75, 35, 54, 50], ⟨457, false, (164567/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [50, 73, 3, 47, 78, 75, 27], ⟨156, true, (45491/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [51, 74, 4, 48, 30, 75, 44], ⟨569, true, (31689/250000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (31689/250000)⟩, ⟨156, true, (45491/200000)⟩, ⟨457, false, (164567/500000)⟩, ⟨127, true, (10209/100000)⟩, ⟨267, true, (169889/1000000)⟩, ⟨367, true, (82747/500000)⟩, ⟨378, true, (227113/1000000)⟩, ⟨368, true, (128057/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [14, 29, 78, 11, 55, 17], ⟨578, false, (115351/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [56, 72, 8, 80, 15, 55], ⟨136, false, (33723/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 72, 7, 80, 33, 74, 2], ⟨579, true, (127491/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 70, 74, 12, 37, 11, 89], ⟨236, true, (54143/500000)⟩⟩, ⟨.polynomial 1, [96, 95, 14], ⟨45, true, (7511/20000)⟩⟩, ⟨.polynomial 49, [96, 92, 14], ⟨56, true, (88333/250000)⟩⟩, ⟨.polynomial 66, [90, 28, 19], ⟨245, true, (80931/250000)⟩⟩, ⟨.polynomial 50, [91, 11, 82], ⟨247, true, (355889/1000000)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (355889/1000000)⟩, ⟨245, true, (80931/250000)⟩, ⟨56, true, (88333/250000)⟩, ⟨45, true, (7511/20000)⟩, ⟨236, true, (54143/500000)⟩, ⟨579, true, (127491/1000000)⟩, ⟨136, false, (33723/62500)⟩, ⟨578, false, (115351/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨247, true, (355889/1000000)⟩, ⟨245, true, (80931/250000)⟩, ⟨56, true, (88333/250000)⟩, ⟨45, true, (7511/20000)⟩, ⟨236, true, (54143/500000)⟩, ⟨579, true, (127491/1000000)⟩, ⟨569, true, (31689/250000)⟩, ⟨156, true, (45491/200000)⟩, ⟨457, false, (164567/500000)⟩, ⟨127, true, (10209/100000)⟩, ⟨267, true, (169889/1000000)⟩, ⟨367, true, (82747/500000)⟩, ⟨378, true, (227113/1000000)⟩, ⟨368, true, (128057/1000000)⟩, ⟨567, true, (41833/250000)⟩, ⟨179, true, (124599/1000000)⟩, ⟨456, true, (12183/125000)⟩, ⟨135, false, (44517/62500)⟩, ⟨28, true, (79941/500000)⟩, ⟨24, true, (5469/12500)⟩, ⟨379, true, (62541/500000)⟩, ⟨257, true, (144137/1000000)⟩, ⟨157, true, (7367/50000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 24, 28, 29, 33, 37, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [21, 9, 22], ⟨125, true, (393567/1000000)⟩⟩, ⟨.polynomial 73, [10, 11, 45], ⟨126, true, (364979/1000000)⟩⟩, ⟨.polynomial 74, [11, 59, 17], ⟨129, true, (319689/1000000)⟩⟩, ⟨.polynomial 51, [26, 56, 19], ⟨345, true, (287743/1000000)⟩⟩, ⟨.polynomial 75, [27, 15, 53], ⟨347, true, (355773/1000000)⟩⟩, ⟨.polynomial 52, [58, 18, 50], ⟨358, true, (314057/1000000)⟩⟩, ⟨.polynomial 53, [58, 17, 50], ⟨136, true, (175747/500000)⟩⟩, ⟨.polynomial 54, [59, 19, 49], ⟨138, true, (413113/1000000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (413113/1000000)⟩, ⟨136, true, (175747/500000)⟩, ⟨358, true, (314057/1000000)⟩, ⟨347, true, (355773/1000000)⟩, ⟨345, true, (287743/1000000)⟩, ⟨129, true, (319689/1000000)⟩, ⟨126, true, (364979/1000000)⟩, ⟨125, true, (393567/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [60, 28, 23], ⟨139, true, (342681/1000000)⟩⟩, ⟨.polynomial 2, [16, 54, 52], ⟨158, true, (82691/200000)⟩⟩, ⟨.polynomial 68, [24, 55, 51], ⟨578, true, (88333/250000)⟩⟩, ⟨.polynomial 6, [81, 5, 79, 71, 48], ⟨235, true, (5361/31250)⟩⟩, ⟨.polynomial 57, [15, 70, 79, 13, 52], ⟨456, true, (48739/500000)⟩⟩, ⟨.polynomial 12, [14, 59, 12, 63, 40], ⟨259, true, (109/500)⟩⟩, ⟨.polynomial 13, [10, 60, 68, 64, 41], ⟨359, true, (16211/62500)⟩⟩, ⟨.polynomial 60, [71, 61, 6, 66, 32], ⟨149, true, (89139/500000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (89139/500000)⟩, ⟨359, true, (16211/62500)⟩, ⟨259, true, (109/500)⟩, ⟨456, true, (48739/500000)⟩, ⟨235, true, (5361/31250)⟩, ⟨578, true, (88333/250000)⟩, ⟨158, true, (82691/200000)⟩, ⟨139, true, (342681/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [70, 58, 68, 6, 44], ⟨157, true, (147343/1000000)⟩⟩, ⟨.polynomial 69, [83, 38, 82, 17, 25], ⟨27, true, (141287/1000000)⟩⟩, ⟨.polynomial 70, [84, 7, 83, 65, 26], ⟨78, true, (178671/1000000)⟩⟩, ⟨.polynomial 61, [65, 85, 3, 84, 69, 82, 46], ⟨79, true, (110711/1000000)⟩⟩, ⟨.polynomial 71, [25, 38, 77, 84, 6, 1, 54], ⟨257, true, (7209/50000)⟩⟩, ⟨.polynomial 21, [40, 74, 79, 89, 88, 9, 52], ⟨26, true, (50311/200000)⟩⟩, ⟨.polynomial 25, [68, 45, 6, 75, 72, 15, 49], ⟨369, true, (95287/500000)⟩⟩, ⟨.polynomial 26, [11, 48, 76, 82, 27, 74, 53], ⟨256, true, (13329/100000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (13329/100000)⟩, ⟨369, true, (95287/500000)⟩, ⟨26, true, (50311/200000)⟩, ⟨257, true, (7209/50000)⟩, ⟨79, true, (110711/1000000)⟩, ⟨78, true, (178671/1000000)⟩, ⟨27, true, (141287/1000000)⟩, ⟨157, true, (147343/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 30, [94, 29, 12, 4, 92, 81, 63], ⟨379, true, (125097/1000000)⟩⟩, ⟨.polynomial 31, [3, 92, 83], ⟨24, true, (87511/200000)⟩⟩, ⟨.polynomial 35, [84, 2, 13], ⟨245, true, (40471/125000)⟩⟩, ⟨.polynomial 76, [6, 36, 10], ⟨125, true, (393613/1000000)⟩⟩, ⟨.polynomial 37, [51, 81, 15], ⟨345, true, (287757/1000000)⟩⟩, ⟨.polynomial 72, [46, 58, 21], ⟨158, false, (733469/1000000)⟩⟩, ⟨.polynomial 65, [4, 66], ⟨28, true, (31979/200000)⟩⟩, ⟨.polynomial 47, [2], ⟨135, false, (712243/1000000)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (712243/1000000)⟩, ⟨28, true, (31979/200000)⟩, ⟨158, false, (733469/1000000)⟩, ⟨345, true, (287757/1000000)⟩, ⟨125, true, (393613/1000000)⟩, ⟨245, true, (40471/125000)⟩, ⟨24, true, (87511/200000)⟩, ⟨379, true, (125097/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [72, 90, 99, 10, 35, 5], ⟨456, true, (24371/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [72, 12, 98, 15, 95, 30, 79], ⟨179, true, (623/5000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [72, 91, 14, 16, 102, 22, 19], ⟨357, true, (32873/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 92, 15, 17, 38, 8, 85], ⟨457, true, (9479/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 93, 16, 18, 38, 12, 42], ⟨567, true, (41843/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 26, 18, 102, 107, 25, 97], ⟨237, true, (21867/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 63, 36, 96, 98, 93, 30], ⟨368, true, (32051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 63, 48, 39, 99, 94, 31], ⟨378, true, (227719/1000000)⟩⟩]
def state51 : List Endpoint := [⟨378, true, (227719/1000000)⟩, ⟨368, true, (32051/250000)⟩, ⟨237, true, (21867/200000)⟩, ⟨567, true, (41843/250000)⟩, ⟨457, true, (9479/50000)⟩, ⟨357, true, (32873/125000)⟩, ⟨179, true, (623/5000)⟩, ⟨456, true, (24371/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨378, true, (227719/1000000)⟩, ⟨368, true, (32051/250000)⟩, ⟨237, true, (21867/200000)⟩, ⟨567, true, (41843/250000)⟩, ⟨457, true, (9479/50000)⟩, ⟨357, true, (32873/125000)⟩, ⟨179, true, (623/5000)⟩, ⟨456, true, (24371/250000)⟩, ⟨135, false, (712243/1000000)⟩, ⟨28, true, (31979/200000)⟩, ⟨158, false, (733469/1000000)⟩, ⟨125, true, (393613/1000000)⟩, ⟨24, true, (87511/200000)⟩, ⟨379, true, (125097/1000000)⟩, ⟨256, true, (13329/100000)⟩, ⟨369, true, (95287/500000)⟩, ⟨257, true, (7209/50000)⟩, ⟨157, true, (147343/1000000)⟩, ⟨359, true, (16211/62500)⟩, ⟨235, true, (5361/31250)⟩, ⟨136, true, (175747/500000)⟩, ⟨347, true, (355773/1000000)⟩, ⟨247, true, (355889/1000000)⟩, ⟨236, true, (54143/500000)⟩, ⟨579, true, (127491/1000000)⟩, ⟨127, true, (10209/100000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 23, 25, 28, 33, 35, 40, 44, 45, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [35, 6, 60, 25, 23, 20, 15], ⟨367, true, (165601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 8, 57, 27, 3, 23, 17], ⟨267, true, (33987/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [35, 29, 57, 23, 36, 32], ⟨457, false, (3291/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [32, 55, 2, 29, 60, 57, 20], ⟨156, true, (227463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [33, 56, 3, 30, 22, 57, 28], ⟨569, true, (63381/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [13, 22, 60, 10, 37, 15], ⟨578, false, (57581/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [38, 54, 7, 62, 14, 37], ⟨136, false, (16861/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 54, 6, 62, 25, 56, 2], ⟨579, true, (15937/125000)⟩⟩]
def state52 : List Endpoint := [⟨579, true, (15937/125000)⟩, ⟨136, false, (16861/31250)⟩, ⟨578, false, (57581/100000)⟩, ⟨569, true, (63381/500000)⟩, ⟨156, true, (227463/1000000)⟩, ⟨457, false, (3291/10000)⟩, ⟨267, true, (33987/200000)⟩, ⟨367, true, (165601/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 52, 56, 11, 27, 10, 71], ⟨236, true, (4333/40000)⟩⟩, ⟨.polynomial 1, [77, 76, 13], ⟨45, true, (18779/50000)⟩⟩, ⟨.polynomial 49, [77, 74, 13], ⟨56, true, (88343/250000)⟩⟩, ⟨.polynomial 66, [72, 25, 18], ⟨245, true, (161887/500000)⟩⟩, ⟨.polynomial 50, [73, 10, 64], ⟨247, true, (71187/200000)⟩⟩, ⟨.polynomial 73, [38, 11, 60], ⟨126, true, (14601/40000)⟩⟩, ⟨.polynomial 74, [39, 74, 20], ⟨129, true, (31969/100000)⟩⟩, ⟨.polynomial 51, [41, 71, 22], ⟨345, true, (287763/1000000)⟩⟩]
def state53 : List Endpoint := [⟨345, true, (287763/1000000)⟩, ⟨129, true, (31969/100000)⟩, ⟨126, true, (14601/40000)⟩, ⟨247, true, (71187/200000)⟩, ⟨245, true, (161887/500000)⟩, ⟨56, true, (88343/250000)⟩, ⟨45, true, (18779/50000)⟩, ⟨236, true, (4333/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 75, [42, 15, 68], ⟨347, true, (8897/25000)⟩⟩, ⟨.polynomial 52, [73, 18, 65], ⟨358, true, (78551/250000)⟩⟩, ⟨.polynomial 53, [73, 17, 65], ⟨136, true, (351601/1000000)⟩⟩, ⟨.polynomial 54, [74, 19, 64], ⟨138, true, (413719/1000000)⟩⟩, ⟨.polynomial 55, [75, 33, 26], ⟨139, true, (342697/1000000)⟩⟩, ⟨.polynomial 2, [17, 69, 67], ⟨158, true, (413463/1000000)⟩⟩, ⟨.polynomial 68, [25, 70, 66], ⟨578, true, (88343/250000)⟩⟩, ⟨.polynomial 6, [95, 5, 93, 86, 63], ⟨235, true, (8579/50000)⟩⟩]
def state54 : List Endpoint := [⟨235, true, (8579/50000)⟩, ⟨578, true, (88343/250000)⟩, ⟨158, true, (413463/1000000)⟩, ⟨139, true, (342697/1000000)⟩, ⟨138, true, (413719/1000000)⟩, ⟨136, true, (351601/1000000)⟩, ⟨358, true, (78551/250000)⟩, ⟨347, true, (8897/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [14, 85, 93, 12, 67], ⟨456, true, (97489/1000000)⟩⟩, ⟨.polynomial 12, [13, 74, 36, 78, 55], ⟨259, true, (218029/1000000)⟩⟩, ⟨.polynomial 13, [10, 75, 83, 79, 56], ⟨359, true, (129691/500000)⟩⟩, ⟨.polynomial 60, [86, 76, 6, 81, 35], ⟨149, true, (178289/1000000)⟩⟩, ⟨.polynomial 16, [85, 73, 83, 6, 59], ⟨157, true, (9209/62500)⟩⟩, ⟨.polynomial 69, [97, 45, 96, 16, 26], ⟨27, true, (70663/500000)⟩⟩, ⟨.polynomial 70, [98, 7, 97, 80, 27], ⟨78, true, (178701/1000000)⟩⟩, ⟨.polynomial 61, [80, 99, 3, 98, 84, 96, 61], ⟨79, true, (22143/200000)⟩⟩]
def state55 : List Endpoint := [⟨79, true, (22143/200000)⟩, ⟨78, true, (178701/1000000)⟩, ⟨27, true, (70663/500000)⟩, ⟨157, true, (9209/62500)⟩, ⟨149, true, (178289/1000000)⟩, ⟨359, true, (129691/500000)⟩, ⟨259, true, (218029/1000000)⟩, ⟨456, true, (97489/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨79, true, (22143/200000)⟩, ⟨78, true, (178701/1000000)⟩, ⟨27, true, (70663/500000)⟩, ⟨157, true, (9209/62500)⟩, ⟨149, true, (178289/1000000)⟩, ⟨359, true, (129691/500000)⟩, ⟨259, true, (218029/1000000)⟩, ⟨456, true, (97489/1000000)⟩, ⟨235, true, (8579/50000)⟩, ⟨578, true, (88343/250000)⟩, ⟨138, true, (413719/1000000)⟩, ⟨136, true, (351601/1000000)⟩, ⟨347, true, (8897/25000)⟩, ⟨129, true, (31969/100000)⟩, ⟨126, true, (14601/40000)⟩, ⟨247, true, (71187/200000)⟩, ⟨56, true, (88343/250000)⟩, ⟨45, true, (18779/50000)⟩, ⟨236, true, (4333/40000)⟩, ⟨579, true, (15937/125000)⟩, ⟨569, true, (63381/500000)⟩, ⟨179, true, (623/5000)⟩, ⟨135, false, (712243/1000000)⟩, ⟨28, true, (31979/200000)⟩, ⟨24, true, (87511/200000)⟩, ⟨127, true, (10209/100000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨347, false, (557669/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (30900810239/50000000000)⟩, ⟨358, false, (43431/100000)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨129, false, (541204309907/1000000000000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨48, false, (324583/500000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 27, 38, 40, 41, 44, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [19, 23, 59, 65, 6, 1, 37], ⟨257, true, (144197/1000000)⟩⟩, ⟨.polynomial 21, [25, 56, 61, 70, 69, 9, 35], ⟨26, true, (15723/62500)⟩⟩, ⟨.polynomial 25, [50, 28, 6, 57, 54, 13, 32], ⟨369, true, (19061/100000)⟩⟩, ⟨.polynomial 26, [11, 31, 58, 64, 21, 56, 36], ⟨256, true, (133303/1000000)⟩⟩, ⟨.polynomial 30, [75, 23, 12, 4, 73, 63, 46], ⟨379, true, (125103/1000000)⟩⟩, ⟨.polynomial 31, [3, 73, 65], ⟨24, true, (6837/15625)⟩⟩, ⟨.polynomial 35, [66, 2, 13], ⟨245, true, (20237/62500)⟩⟩, ⟨.polynomial 76, [6, 32, 10], ⟨125, true, (393631/1000000)⟩⟩]
def state56 : List Endpoint := [⟨125, true, (393631/1000000)⟩, ⟨245, true, (20237/62500)⟩, ⟨24, true, (6837/15625)⟩, ⟨379, true, (125103/1000000)⟩, ⟨256, true, (133303/1000000)⟩, ⟨369, true, (19061/100000)⟩, ⟨26, true, (15723/62500)⟩, ⟨257, true, (144197/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [34, 63, 15], ⟨345, true, (35971/125000)⟩⟩, ⟨.polynomial 72, [31, 41, 19], ⟨158, false, (366417/500000)⟩⟩, ⟨.polynomial 77, [64, 5, 31], ⟨139, true, (342703/1000000)⟩⟩, ⟨.polynomial 65, [5, 50], ⟨28, true, (1599/10000)⟩⟩, ⟨.polynomial 47, [3], ⟨135, false, (89029/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [56, 73, 81, 11, 30, 6], ⟨456, true, (24373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [55, 73, 14, 16, 83, 22, 19], ⟨357, true, (8219/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 74, 15, 17, 32, 8, 67], ⟨457, true, (23699/125000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (23699/125000)⟩, ⟨357, true, (8219/31250)⟩, ⟨456, true, (24373/250000)⟩, ⟨135, false, (89029/125000)⟩, ⟨28, true, (1599/10000)⟩, ⟨139, true, (342703/1000000)⟩, ⟨158, false, (366417/500000)⟩, ⟨345, true, (35971/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [57, 75, 16, 18, 32, 12, 36], ⟨567, true, (33477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 26, 18, 83, 88, 25, 79], ⟨237, true, (3417/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 46, 32, 78, 80, 75, 28], ⟨368, true, (128271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 46, 44, 34, 81, 76, 29], ⟨378, true, (28499/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [55, 41, 79, 45, 38, 31, 17], ⟨367, true, (165651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [55, 7, 76, 47, 3, 36, 20], ⟨267, true, (169953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [55, 49, 76, 34, 56, 52], ⟨457, false, (329083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [52, 74, 2, 49, 28, 75, 42], ⟨569, true, (31691/250000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (31691/250000)⟩, ⟨457, false, (329083/1000000)⟩, ⟨267, true, (169953/1000000)⟩, ⟨367, true, (165651/1000000)⟩, ⟨378, true, (28499/125000)⟩, ⟨368, true, (128271/1000000)⟩, ⟨237, true, (3417/31250)⟩, ⟨567, true, (33477/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [11, 27, 78, 9, 56, 14], ⟨578, false, (575387/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [57, 72, 6, 80, 12, 56], ⟨136, false, (269773/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [0, 72, 5, 80, 31, 74, 2], ⟨579, true, (63749/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 71, 74, 10, 35, 9, 89], ⟨236, true, (54171/500000)⟩⟩, ⟨.polynomial 1, [95, 94, 12], ⟨45, true, (46949/125000)⟩⟩, ⟨.polynomial 49, [95, 92, 12], ⟨56, true, (70677/200000)⟩⟩, ⟨.polynomial 66, [90, 26, 16], ⟨245, true, (64759/200000)⟩⟩, ⟨.polynomial 50, [91, 9, 82], ⟨247, true, (355953/1000000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (355953/1000000)⟩, ⟨245, true, (64759/200000)⟩, ⟨56, true, (70677/200000)⟩, ⟨45, true, (46949/125000)⟩, ⟨236, true, (54171/500000)⟩, ⟨579, true, (63749/500000)⟩, ⟨136, false, (269773/500000)⟩, ⟨578, false, (575387/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨247, true, (355953/1000000)⟩, ⟨245, true, (64759/200000)⟩, ⟨56, true, (70677/200000)⟩, ⟨45, true, (46949/125000)⟩, ⟨236, true, (54171/500000)⟩, ⟨579, true, (63749/500000)⟩, ⟨569, true, (31691/250000)⟩, ⟨457, false, (329083/1000000)⟩, ⟨267, true, (169953/1000000)⟩, ⟨367, true, (165651/1000000)⟩, ⟨378, true, (28499/125000)⟩, ⟨368, true, (128271/1000000)⟩, ⟨567, true, (33477/200000)⟩, ⟨135, false, (89029/125000)⟩, ⟨28, true, (1599/10000)⟩, ⟨139, true, (342703/1000000)⟩, ⟨125, true, (393631/1000000)⟩, ⟨24, true, (6837/15625)⟩, ⟨257, true, (144197/1000000)⟩, ⟨129, true, (31969/100000)⟩, ⟨179, true, (623/5000)⟩, ⟨127, true, (10209/100000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨89, false, (859171/1000000)⟩, ⟨58, false, (859171/1000000)⟩, ⟨38, false, (23845965461/50000000000)⟩, ⟨29, false, (536603740871/1000000000000)⟩, ⟨25, false, (166786898531/250000000000)⟩, ⟨24, false, (166786898531/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (56569/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 24, 26, 31, 45, 53, 57, 58, 59, 60, 62, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 73, [21, 8, 37], ⟨126, true, (365043/1000000)⟩⟩, ⟨.polynomial 75, [23, 10, 43], ⟨347, true, (35593/100000)⟩⟩, ⟨.polynomial 52, [48, 13, 40], ⟨358, true, (314271/1000000)⟩⟩, ⟨.polynomial 54, [48, 13, 39], ⟨138, true, (51749/125000)⟩⟩, ⟨.polynomial 68, [16, 42, 39], ⟨578, true, (70677/200000)⟩⟩, ⟨.polynomial 6, [66, 2, 64, 58, 36], ⟨235, true, (171593/1000000)⟩⟩, ⟨.polynomial 57, [9, 57, 64, 7, 40], ⟨456, true, (48747/500000)⟩⟩, ⟨.polynomial 12, [8, 46, 23, 50, 32], ⟨259, true, (218041/1000000)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (218041/1000000)⟩, ⟨456, true, (48747/500000)⟩, ⟨235, true, (171593/1000000)⟩, ⟨578, true, (70677/200000)⟩, ⟨138, true, (51749/125000)⟩, ⟨358, true, (314271/1000000)⟩, ⟨347, true, (35593/100000)⟩, ⟨126, true, (365043/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [57, 47, 23, 52, 21], ⟨149, true, (89147/500000)⟩⟩, ⟨.polynomial 69, [66, 27, 65, 9, 16], ⟨27, true, (4417/31250)⟩⟩, ⟨.polynomial 70, [67, 5, 66, 50, 17], ⟨78, true, (89357/500000)⟩⟩, ⟨.polynomial 61, [50, 68, 2, 67, 54, 65, 36], ⟨79, true, (27679/250000)⟩⟩, ⟨.polynomial 71, [17, 26, 62, 67, 4, 1, 41], ⟨257, true, (36051/250000)⟩⟩, ⟨.polynomial 21, [30, 59, 64, 72, 71, 7, 40], ⟨26, true, (125787/500000)⟩⟩, ⟨.polynomial 26, [8, 38, 60, 66, 18, 58, 40], ⟨256, true, (13331/100000)⟩⟩, ⟨.polynomial 30, [76, 20, 9, 3, 74, 65, 48], ⟨379, true, (62553/500000)⟩⟩]
def state61 : List Endpoint := [⟨379, true, (62553/500000)⟩, ⟨256, true, (13331/100000)⟩, ⟨26, true, (125787/500000)⟩, ⟨257, true, (36051/250000)⟩, ⟨79, true, (27679/250000)⟩, ⟨78, true, (89357/500000)⟩, ⟨27, true, (4417/31250)⟩, ⟨149, true, (89147/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [67, 1, 9], ⟨245, true, (80951/250000)⟩⟩, ⟨.polynomial 37, [39, 63, 10], ⟨345, true, (287773/1000000)⟩⟩, ⟨.polynomial 77, [63, 2, 38], ⟨139, true, (171353/500000)⟩⟩, ⟨.polynomial 47, [1], ⟨135, false, (712227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [54, 71, 78, 6, 23, 3], ⟨456, true, (19499/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 71, 9, 11, 24, 4, 64], ⟨457, true, (189597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [54, 72, 10, 12, 24, 7, 28], ⟨567, true, (16739/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 18, 12, 79, 84, 17, 76], ⟨237, true, (109347/1000000)⟩⟩]
def state62 : List Endpoint := [⟨237, true, (109347/1000000)⟩, ⟨567, true, (16739/100000)⟩, ⟨457, true, (189597/1000000)⟩, ⟨456, true, (19499/200000)⟩, ⟨135, false, (712227/1000000)⟩, ⟨139, true, (171353/500000)⟩, ⟨345, true, (287773/1000000)⟩, ⟨245, true, (80951/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨237, true, (109347/1000000)⟩, ⟨567, true, (16739/100000)⟩, ⟨457, true, (189597/1000000)⟩, ⟨456, true, (19499/200000)⟩, ⟨135, false, (712227/1000000)⟩, ⟨139, true, (171353/500000)⟩, ⟨257, true, (36051/250000)⟩, ⟨138, true, (51749/125000)⟩, ⟨347, true, (35593/100000)⟩, ⟨126, true, (365043/1000000)⟩, ⟨247, true, (355953/1000000)⟩, ⟨129, true, (31969/100000)⟩, ⟨346, true, (97279/1000000)⟩, ⟨147, true, (38529/250000)⟩, ⟨146, true, (28831/200000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10222342069/12500000000)⟩, ⟨345, false, (43431/100000)⟩, ⟨124, false, (21141053081/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2277657931/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (56569/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 11, 20, 22, 23, 24, 43, 46, 47, 48, 49, 50, 51, 52, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [18, 14, 9, 34, 36, 31, 7], ⟨368, true, (128301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [18, 4, 30, 13, 1, 11, 7], ⟨267, true, (4249/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [18, 15, 30, 10, 19, 17], ⟨457, false, (13163/40000)⟩⟩, ⟨.polynomial 1, [43, 42, 5], ⟨45, true, (375597/1000000)⟩⟩, ⟨.polynomial 50, [38, 2, 29], ⟨247, true, (8899/25000)⟩⟩, ⟨.polynomial 51, [17, 34, 8], ⟨345, true, (143887/500000)⟩⟩, ⟨.polynomial 52, [35, 5, 27], ⟨358, true, (314301/1000000)⟩⟩, ⟨.polynomial 68, [8, 28, 26], ⟨578, true, (35339/100000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (35339/100000)⟩, ⟨358, true, (314301/1000000)⟩, ⟨345, true, (143887/500000)⟩, ⟨247, true, (8899/25000)⟩, ⟨45, true, (375597/1000000)⟩, ⟨457, false, (13163/40000)⟩, ⟨267, true, (4249/25000)⟩, ⟨368, true, (128301/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 13, [2, 30, 38, 34, 23], ⟨359, true, (129693/500000)⟩⟩, ⟨.polynomial 60, [41, 31, 14, 36, 13], ⟨149, true, (22287/125000)⟩⟩, ⟨.polynomial 69, [50, 16, 49, 5, 7], ⟨27, true, (141351/1000000)⟩⟩, ⟨.polynomial 70, [51, 3, 50, 34, 8], ⟨78, true, (178719/1000000)⟩⟩, ⟨.polynomial 61, [34, 52, 2, 51, 38, 49, 27], ⟨79, true, (110717/1000000)⟩⟩, ⟨.polynomial 78, [9, 32, 52, 37, 53, 34, 10], ⟨68, true, (158713/1000000)⟩⟩, ⟨.polynomial 79, [3, 1, 47], ⟨29, true, (86267/250000)⟩⟩, ⟨.polynomial 80, [56, 1, 39], ⟨48, true, (344713/1000000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (344713/1000000)⟩, ⟨29, true, (86267/250000)⟩, ⟨68, true, (158713/1000000)⟩, ⟨79, true, (110717/1000000)⟩, ⟨78, true, (178719/1000000)⟩, ⟨27, true, (141351/1000000)⟩, ⟨149, true, (22287/125000)⟩, ⟨359, true, (129693/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨48, true, (344713/1000000)⟩, ⟨29, true, (86267/250000)⟩, ⟨78, true, (178719/1000000)⟩, ⟨359, true, (129693/500000)⟩, ⟨358, true, (314301/1000000)⟩, ⟨129, true, (31969/100000)⟩, ⟨147, true, (38529/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 4, 7, 9, 27, 29, 36, 38, 40, 45, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [16, 2, 7], ⟨18, true, (364719/1000000)⟩⟩]
def state65 : List Endpoint := [⟨18, true, (364719/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-364719/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-31969/100000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-314301/1000000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-129693/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-38529/250000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-178719/1000000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-86267/250000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-344713/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (364719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((364719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (31969/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((31969/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (314301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((314301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (129693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((129693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (38529/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((38529/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (178719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((178719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (86267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((86267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (344713/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((344713/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((161221/1000000),(476067/1000000)), ((46129/250000),(511403/1000000)), ((587527/1000000),(761363/1000000)), ((587527/1000000),(761363/1000000)), ((587527/1000000),(761363/1000000)), ((305571/500000),(836161/1000000)), ((67259/100000),(212053/250000)), ((371277/1000000),(633411/1000000)), ((5431/40000),(422703/1000000)), ((333333/1000000),(675641/1000000)), ((893891/1000000),1), ((161221/1000000),(416253/1000000)), ((24217/125000),(31989/62500)), ((103677/125000),1)]

def box0 : Box := [((35249/250000),(122317/250000)), ((32609/250000),(529111/1000000)), ((56569/100000),(194307/250000)), ((56569/100000),(157999/200000)), ((56569/100000),(157999/200000)), ((117227/200000),(853987/1000000)), ((163181/250000),(858203/1000000)), ((169203/500000),(664897/1000000)), ((64981/500000),(447091/1000000)), ((12423/40000),(707777/1000000)), ((870323/1000000),1), ((141003/1000000),(432683/1000000)), ((171819/1000000),(67909/125000)), ((48527/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(35249/250000)⟩, ⟨1,1,true,(32609/250000)⟩, ⟨2,11,false,(432683/1000000)⟩, ⟨3,0,false,(122317/250000)⟩, ⟨4,11,true,(141003/1000000)⟩, ⟨5,5,true,(117227/200000)⟩, ⟨6,12,true,(171819/1000000)⟩, ⟨7,2,false,(194307/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((35249/250000),(122317/250000)), ((32609/250000),(529111/1000000)), ((56569/100000),(194307/250000)), ((571169/1000000),(157999/200000)), ((56569/100000),(157999/200000)), ((117227/200000),(424779/500000)), ((163181/250000),(856701/1000000)), ((169203/500000),(664897/1000000)), ((131251/1000000),(447091/1000000)), ((12423/40000),(5501/8000)), ((879991/1000000),1), ((141003/1000000),(432683/1000000)), ((171819/1000000),(530609/1000000)), ((79387/100000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(879991/1000000)⟩, ⟨8,3,true,(571169/1000000)⟩, ⟨9,12,false,(530609/1000000)⟩, ⟨10,5,false,(424779/500000)⟩, ⟨10,13,true,(79387/100000)⟩, ⟨11,6,false,(856701/1000000)⟩, ⟨12,8,true,(131251/1000000)⟩, ⟨13,9,false,(5501/8000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((71893/500000),(122317/250000)), ((32609/250000),(529111/1000000)), ((56569/100000),(194307/250000)), ((571169/1000000),(157999/200000)), ((56569/100000),(194307/250000)), ((117227/200000),(424779/500000)), ((65869/100000),(856701/1000000)), ((86859/250000),(326951/500000)), ((131251/1000000),(218571/500000)), ((63943/200000),(5501/8000)), ((879991/1000000),1), ((71893/500000),(432683/1000000)), ((171819/1000000),(530609/1000000)), ((79387/100000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(63943/200000)⟩, ⟨15,7,false,(326951/500000)⟩, ⟨16,7,true,(86859/250000)⟩, ⟨17,8,false,(218571/500000)⟩, ⟨18,6,true,(65869/100000)⟩, ⟨19,4,false,(194307/250000)⟩, ⟨20,0,true,(71893/500000)⟩, ⟨21,11,true,(71893/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((18027/125000),(122317/250000)), ((41831/250000),(16293/31250)), ((571169/1000000),(194307/250000)), ((571169/1000000),(194307/250000)), ((571169/1000000),(194307/250000)), ((117227/200000),(169277/200000)), ((65869/100000),(856701/1000000)), ((86859/250000),(326951/500000)), ((131251/1000000),(218571/500000)), ((63943/200000),(5501/8000)), ((879991/1000000),1), ((71893/500000),(432683/1000000)), ((171819/1000000),(530609/1000000)), ((79387/100000),1)]
def cutGroup3 : List Cut := [⟨22,5,false,(169277/200000)⟩, ⟨23,1,true,(26473/200000)⟩, ⟨24,3,false,(194307/250000)⟩, ⟨24,4,true,(571169/1000000)⟩, ⟨25,1,false,(16293/31250)⟩, ⟨26,2,true,(571169/1000000)⟩, ⟨0,0,true,(18027/125000)⟩, ⟨27,1,true,(41831/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((18027/125000),(240833/500000)), ((41831/250000),(16293/31250)), ((571169/1000000),(77121/100000)), ((571169/1000000),(194307/250000)), ((571169/1000000),(194307/250000)), ((603337/1000000),(169277/200000)), ((65869/100000),(856701/1000000)), ((86859/250000),(326951/500000)), ((131251/1000000),(218571/500000)), ((63943/200000),(5501/8000)), ((88547/100000),1), ((152483/1000000),(427467/1000000)), ((187091/1000000),(530609/1000000)), ((79387/100000),1)]
def cutGroup4 : List Cut := [⟨28,11,false,(86503/200000)⟩, ⟨2,11,false,(427467/1000000)⟩, ⟨3,0,false,(240833/500000)⟩, ⟨4,11,true,(152483/1000000)⟩, ⟨5,5,true,(603337/1000000)⟩, ⟨6,12,true,(187091/1000000)⟩, ⟨7,2,false,(77121/100000)⟩, ⟨7,10,true,(88547/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((18027/125000),(240833/500000)), ((41831/250000),(16293/31250)), ((571169/1000000),(77121/100000)), ((57959/100000),(194307/250000)), ((571169/1000000),(194307/250000)), ((603337/1000000),(84241/100000)), ((65869/100000),(42557/50000)), ((86859/250000),(326951/500000)), ((333/2500),(218571/500000)), ((81009/250000),(169903/250000)), ((88547/100000),1), ((152483/1000000),(427467/1000000)), ((187091/1000000),(258921/500000)), ((204619/250000),1)]
def cutGroup5 : List Cut := [⟨8,3,true,(57959/100000)⟩, ⟨9,12,false,(258921/500000)⟩, ⟨10,5,false,(84241/100000)⟩, ⟨10,13,true,(204619/250000)⟩, ⟨11,6,false,(42557/50000)⟩, ⟨12,8,true,(333/2500)⟩, ⟨13,9,false,(169903/250000)⟩, ⟨14,9,true,(81009/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((77001/500000),(240833/500000)), ((41831/250000),(16293/31250)), ((571169/1000000),(77121/100000)), ((57959/100000),(194307/250000)), ((571169/1000000),(77121/100000)), ((603337/1000000),(420393/500000)), ((664169/1000000),(42557/50000)), ((360587/1000000),(640231/1000000)), ((333/2500),(427231/1000000)), ((81009/250000),(169903/250000)), ((88547/100000),1), ((77001/500000),(427467/1000000)), ((187091/1000000),(258921/500000)), ((204619/250000),1)]
def cutGroup6 : List Cut := [⟨15,7,false,(640231/1000000)⟩, ⟨16,7,true,(360587/1000000)⟩, ⟨17,8,false,(427231/1000000)⟩, ⟨18,6,true,(664169/1000000)⟩, ⟨19,4,false,(77121/100000)⟩, ⟨20,0,true,(77001/500000)⟩, ⟨21,11,true,(77001/500000)⟩, ⟨22,5,false,(420393/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((77001/500000),(476067/1000000)), ((46129/250000),(258821/500000)), ((57959/100000),(77121/100000)), ((57959/100000),(77121/100000)), ((57959/100000),(77121/100000)), ((603337/1000000),(420393/500000)), ((664169/1000000),(42557/50000)), ((360587/1000000),(640231/1000000)), ((333/2500),(427231/1000000)), ((81009/250000),(169903/250000)), ((88547/100000),1), ((77001/500000),(416253/1000000)), ((187091/1000000),(258921/500000)), ((204619/250000),1)]
def cutGroup7 : List Cut := [⟨24,3,false,(77121/100000)⟩, ⟨24,4,true,(57959/100000)⟩, ⟨25,1,false,(258821/500000)⟩, ⟨26,2,true,(57959/100000)⟩, ⟨27,1,true,(46129/250000)⟩, ⟨28,11,false,(426497/1000000)⟩, ⟨2,11,false,(416253/1000000)⟩, ⟨3,0,false,(476067/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((77001/500000),(476067/1000000)), ((46129/250000),(258821/500000)), ((57959/100000),(761363/1000000)), ((587527/1000000),(77121/100000)), ((57959/100000),(77121/100000)), ((305571/500000),(419477/500000)), ((664169/1000000),(42557/50000)), ((360587/1000000),(640231/1000000)), ((333/2500),(427231/1000000)), ((81009/250000),(169903/250000)), ((893891/1000000),1), ((31703/200000),(416253/1000000)), ((24217/125000),(31989/62500)), ((204619/250000),1)]
def cutGroup8 : List Cut := [⟨4,11,true,(31703/200000)⟩, ⟨5,5,true,(305571/500000)⟩, ⟨6,12,true,(24217/125000)⟩, ⟨7,2,false,(761363/1000000)⟩, ⟨7,10,true,(893891/1000000)⟩, ⟨8,3,true,(587527/1000000)⟩, ⟨9,12,false,(31989/62500)⟩, ⟨10,5,false,(419477/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((77001/500000),(476067/1000000)), ((46129/250000),(258821/500000)), ((57959/100000),(761363/1000000)), ((587527/1000000),(77121/100000)), ((57959/100000),(77121/100000)), ((305571/500000),(419477/500000)), ((664169/1000000),(212053/250000)), ((371277/1000000),(633411/1000000)), ((5431/40000),(422703/1000000)), ((333333/1000000),(675641/1000000)), ((893891/1000000),1), ((31703/200000),(416253/1000000)), ((24217/125000),(31989/62500)), ((103677/125000),1)]
def cutGroup9 : List Cut := [⟨10,13,true,(103677/125000)⟩, ⟨11,6,false,(212053/250000)⟩, ⟨12,8,true,(5431/40000)⟩, ⟨13,9,false,(675641/1000000)⟩, ⟨14,9,true,(333333/1000000)⟩, ⟨15,7,false,(633411/1000000)⟩, ⟨16,7,true,(371277/1000000)⟩, ⟨17,8,false,(422703/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((161221/1000000),(476067/1000000)), ((46129/250000),(511403/1000000)), ((57959/100000),(761363/1000000)), ((587527/1000000),(761363/1000000)), ((587527/1000000),(761363/1000000)), ((305571/500000),(836161/1000000)), ((67259/100000),(212053/250000)), ((371277/1000000),(633411/1000000)), ((5431/40000),(422703/1000000)), ((333333/1000000),(675641/1000000)), ((893891/1000000),1), ((161221/1000000),(416253/1000000)), ((24217/125000),(31989/62500)), ((103677/125000),1)]
def cutGroup10 : List Cut := [⟨18,6,true,(67259/100000)⟩, ⟨19,4,false,(761363/1000000)⟩, ⟨20,0,true,(161221/1000000)⟩, ⟨21,11,true,(161221/1000000)⟩, ⟨22,5,false,(836161/1000000)⟩, ⟨24,3,false,(761363/1000000)⟩, ⟨24,4,true,(587527/1000000)⟩, ⟨25,1,false,(511403/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨26,2,true,(587527/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-115924601951/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((44034389517/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-78563284227/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-90480959291/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-57676063437/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12890829213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-133424410761/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-34328010891/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-20603/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-3875091303/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((69692461/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-68598647937/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-48896859051/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((70825421/1562500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (7,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((304039370491/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (1,8,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (731411202323/1000000000000)⟩, ⟨145, false, (81367517449/200000000000)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨125, false, (18010245089/25000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨89, false, (838779/1000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨48, false, (300071/500000)⟩, ⟨14, false, (33747/50000)⟩, ⟨45, false, (294156357369/500000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨28, false, (58128794997/125000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (11465878613/50000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (158220865103/1000000000000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨378, true, (24693764921/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (63413284899/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨125, true, (215406474281/500000000000)⟩, ⟨249, true, (404929635529/1000000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (7457167613/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (144114000911/1000000000000)⟩, ⟨36, true, (115924601951/500000000000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (73597162643/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (731411202323/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((731411202323/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (81367517449/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((81367517449/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (147363428121/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((147363428121/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (412473/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((412473/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (396107577727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((396107577727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (412473/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((412473/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (511755023781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((511755023781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (18010245089/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((18010245089/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (102794946529/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((102794946529/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (578704156203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((578704156203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (838779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((838779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (838779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((838779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (300071/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((300071/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (33747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((33747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (294156357369/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((294156357369/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (220462330011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((220462330011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (43330051153/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((43330051153/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (511603424207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((511603424207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (58128794997/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((58128794997/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (15760017683/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((15760017683/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (38873014393/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((38873014393/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (11465878613/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-11465878613/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (158220865103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-158220865103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (103892422273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-103892422273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,7,8) false (24693764921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-24693764921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (587527/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-587527/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (63413284899/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-63413284899/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (215406474281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-215406474281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (404929635529/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-404929635529/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (7457167613/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-7457167613/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (144114000911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-144114000911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (115924601951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-115924601951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (587527/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-587527/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (73597162643/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-73597162643/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(-1,[24, 57]), (-1,[25, 47]), (1,[27, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (-1,[18, 568]), (1,[68, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(-1,[137, 48]), (-1,[178, 34]), (1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(1,[567, 48]), (-1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.2
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 71, 55], ⟨24, true, (166597/500000)⟩⟩, ⟨.polynomial 1, [75, 72, 47], ⟨34, true, (417849/1000000)⟩⟩, ⟨.polynomial 2, [72, 70, 40], ⟨45, true, (17211/50000)⟩⟩, ⟨.polynomial 3, [44, 43, 26], ⟨138, true, (11391/40000)⟩⟩, ⟨.polynomial 4, [34, 32, 28], ⟨158, true, (415317/1000000)⟩⟩, ⟨.polynomial 5, [4, 73, 84, 75, 19], ⟨27, true, (3871/40000)⟩⟩, ⟨.polynomial 6, [4, 74, 81, 76, 20], ⟨37, true, (158929/1000000)⟩⟩, ⟨.polynomial 7, [74, 70, 73, 71, 17], ⟨15, true, (107881/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (107881/1000000)⟩, ⟨37, true, (158929/1000000)⟩, ⟨27, true, (3871/40000)⟩, ⟨158, true, (415317/1000000)⟩, ⟨138, true, (11391/40000)⟩, ⟨45, true, (17211/50000)⟩, ⟨34, true, (417849/1000000)⟩, ⟨24, true, (166597/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 64, 86, 68, 28], ⟨123, true, (29419/250000)⟩⟩, ⟨.polynomial 9, [89, 58, 85, 67, 27], ⟨239, true, (23841/200000)⟩⟩, ⟨.polynomial 10, [90, 52, 85, 68, 25], ⟨235, true, (11423/62500)⟩⟩, ⟨.polynomial 11, [2, 56, 69, 58, 13], ⟨234, true, (6403/50000)⟩⟩, ⟨.polynomial 12, [59, 55, 58, 56, 17], ⟨136, true, (57789/200000)⟩⟩, ⟨.polynomial 13, [10, 68, 84, 70, 33], ⟨456, true, (96071/1000000)⟩⟩, ⟨.polynomial 14, [86, 69, 85, 70, 34], ⟨146, true, (9093/62500)⟩⟩, ⟨.polynomial 15, [3, 0, 70, 62, 23], ⟨346, true, (101139/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (101139/1000000)⟩, ⟨146, true, (9093/62500)⟩, ⟨456, true, (96071/1000000)⟩, ⟨136, true, (57789/200000)⟩, ⟨234, true, (6403/50000)⟩, ⟨235, true, (11423/62500)⟩, ⟨239, true, (23841/200000)⟩, ⟨123, true, (29419/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 45, 8, 52, 17], ⟨59, true, (51673/500000)⟩⟩, ⟨.polynomial 17, [84, 53, 0, 54, 31], ⟨589, true, (126043/1000000)⟩⟩, ⟨.polynomial 18, [10, 0, 85, 47, 18], ⟨59, true, (53417/500000)⟩⟩, ⟨.polynomial 19, [76, 48, 71, 55, 20], ⟨259, true, (83333/500000)⟩⟩, ⟨.polynomial 20, [68, 49, 64, 56, 21], ⟨359, true, (198081/1000000)⟩⟩, ⟨.polynomial 21, [12, 56, 77, 62, 25], ⟨127, true, (23821/250000)⟩⟩, ⟨.polynomial 22, [78, 51, 73, 61, 29], ⟨149, true, (170061/1000000)⟩⟩, ⟨.polynomial 23, [70, 46, 64, 57, 25], ⟨147, true, (153513/1000000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (153513/1000000)⟩, ⟨149, true, (170061/1000000)⟩, ⟨127, true, (23821/250000)⟩, ⟨359, true, (198081/1000000)⟩, ⟨259, true, (83333/500000)⟩, ⟨59, true, (53417/500000)⟩, ⟨589, true, (126043/1000000)⟩, ⟨59, true, (51673/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 47, 65, 19, 26], ⟨157, true, (158221/1000000)⟩⟩, ⟨.polynomial 25, [92, 49, 89, 53, 25], ⟨68, true, (61859/500000)⟩⟩, ⟨.polynomial 26, [67, 95, 49, 24, 22, 96, 39], ⟨378, true, (135257/1000000)⟩⟩, ⟨.polynomial 27, [48, 24, 54, 98, 55, 97, 39], ⟨567, true, (110987/1000000)⟩⟩, ⟨.polynomial 28, [103, 78, 96, 18, 21, 8, 45], ⟨357, true, (36049/200000)⟩⟩, ⟨.polynomial 29, [26, 79, 97, 82, 99, 9, 46], ⟨457, true, (83239/500000)⟩⟩, ⟨.polynomial 30, [29, 73, 85, 105, 101, 19, 35], ⟨26, true, (124401/500000)⟩⟩, ⟨.polynomial 31, [87, 74, 16, 20, 86, 75, 36], ⟨126, true, (353411/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (353411/1000000)⟩, ⟨26, true, (124401/500000)⟩, ⟨457, true, (83239/500000)⟩, ⟨357, true, (36049/200000)⟩, ⟨567, true, (110987/1000000)⟩, ⟨378, true, (135257/1000000)⟩, ⟨68, true, (61859/500000)⟩, ⟨157, true, (158221/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (353411/1000000)⟩, ⟨26, true, (124401/500000)⟩, ⟨457, true, (83239/500000)⟩, ⟨357, true, (36049/200000)⟩, ⟨567, true, (110987/1000000)⟩, ⟨378, true, (135257/1000000)⟩, ⟨68, true, (61859/500000)⟩, ⟨157, true, (158221/1000000)⟩, ⟨147, true, (153513/1000000)⟩, ⟨149, true, (170061/1000000)⟩, ⟨127, true, (23821/250000)⟩, ⟨359, true, (198081/1000000)⟩, ⟨259, true, (83333/500000)⟩, ⟨59, true, (53417/500000)⟩, ⟨346, true, (101139/1000000)⟩, ⟨146, true, (9093/62500)⟩, ⟨456, true, (96071/1000000)⟩, ⟨136, true, (57789/200000)⟩, ⟨234, true, (6403/50000)⟩, ⟨235, true, (11423/62500)⟩, ⟨27, true, (3871/40000)⟩, ⟨145, false, (81367517449/200000000000)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨45, false, (294156357369/500000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (215406474281/500000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (144114000911/1000000000000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 26, 33, 34, 35, 36, 37, 38, 40, 41, 43, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 68, 69, 71, 73, 74, 75, 76, 77, 79, 80, 82, 84, 86, 87, 88, 90, 91, 93, 94, 95, 97, 99, 100, 102, 103, 105, 107, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 3, 46, 19, 59, 52, 25], ⟨267, true, (72377/500000)⟩⟩, ⟨.polynomial 33, [44, 15, 10, 53, 48, 18, 22], ⟨369, true, (32011/250000)⟩⟩, ⟨.polynomial 34, [21, 17, 54, 63, 65, 51, 26], ⟨256, true, (139427/1000000)⟩⟩, ⟨.polynomial 35, [76, 39, 54, 68, 75, 7, 32], ⟨367, true, (23029/200000)⟩⟩, ⟨.polynomial 36, [60, 44, 53, 0, 57, 50, 28], ⟨567, true, (32981/250000)⟩⟩, ⟨.polynomial 37, [79, 46, 24, 69, 78, 62, 39], ⟨379, true, (127357/1000000)⟩⟩, ⟨.polynomial 38, [7, 77, 66], ⟨24, true, (217401/500000)⟩⟩, ⟨.polynomial 39, [77, 76, 9], ⟨45, true, (176239/500000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (176239/500000)⟩, ⟨24, true, (217401/500000)⟩, ⟨379, true, (127357/1000000)⟩, ⟨567, true, (32981/250000)⟩, ⟨367, true, (23029/200000)⟩, ⟨256, true, (139427/1000000)⟩, ⟨369, true, (32011/250000)⟩, ⟨267, true, (72377/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 75, 16], ⟨14, true, (339513/1000000)⟩⟩, ⟨.polynomial 41, [78, 74, 4], ⟨56, true, (79481/250000)⟩⟩, ⟨.polynomial 42, [70, 7, 26], ⟨245, true, (164249/500000)⟩⟩, ⟨.polynomial 43, [71, 10, 57], ⟨247, true, (165377/500000)⟩⟩, ⟨.polynomial 44, [22, 69, 49], ⟨129, true, (70321/250000)⟩⟩, ⟨.polynomial 45, [27, 65, 29], ⟨345, true, (29021/100000)⟩⟩, ⟨.polynomial 46, [28, 10, 60], ⟨347, true, (77321/250000)⟩⟩, ⟨.polynomial 47, [65, 11, 55], ⟨136, true, (60229/200000)⟩⟩]
def state5 : List Endpoint := [⟨136, true, (60229/200000)⟩, ⟨347, true, (77321/250000)⟩, ⟨345, true, (29021/100000)⟩, ⟨129, true, (70321/250000)⟩, ⟨247, true, (165377/500000)⟩, ⟨245, true, (164249/500000)⟩, ⟨56, true, (79481/250000)⟩, ⟨14, true, (339513/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [66, 21, 54], ⟨138, true, (321257/1000000)⟩⟩, ⟨.polynomial 49, [32, 62, 56], ⟨148, true, (10359/31250)⟩⟩, ⟨.polynomial 50, [9, 48], ⟨15, true, (144263/1000000)⟩⟩, ⟨.polynomial 51, [7, 47], ⟨257, true, (4489/31250)⟩⟩, ⟨.polynomial 52, [38], ⟨123, true, (6403/50000)⟩⟩, ⟨.polynomial 53, [2], ⟨13, true, (144263/1000000)⟩⟩, ⟨.polynomial 54, [77], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 55, [9], ⟨135, false, (70979/100000)⟩⟩]
def state6 : List Endpoint := [⟨135, false, (70979/100000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (144263/1000000)⟩, ⟨123, true, (6403/50000)⟩, ⟨257, true, (4489/31250)⟩, ⟨15, true, (144263/1000000)⟩, ⟨148, true, (10359/31250)⟩, ⟨138, true, (321257/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [59, 84, 95, 25, 2, 3, 48], ⟨136, false, (64323/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [60, 85, 96, 26, 17, 14], ⟨456, true, (101823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [61, 86, 97, 27, 17, 87], ⟨146, true, (19317/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [62, 87, 98, 28, 40, 39, 74], ⟨569, true, (106083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [62, 8, 97, 48, 94, 15, 71], ⟨179, true, (15097/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [62, 86, 93, 49, 102, 48, 40], ⟨357, true, (129621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [63, 87, 94, 50, 22, 19, 77], ⟨457, true, (182977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [64, 88, 95, 51, 21, 28, 3], ⟨567, true, (150653/1000000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (150653/1000000)⟩, ⟨457, true, (182977/1000000)⟩, ⟨357, true, (129621/500000)⟩, ⟨179, true, (15097/125000)⟩, ⟨569, true, (106083/1000000)⟩, ⟨146, true, (19317/125000)⟩, ⟨456, true, (101823/1000000)⟩, ⟨136, false, (64323/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [62, 1, 101, 102, 106, 50, 51], ⟨237, true, (28183/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [63, 2, 102, 103, 65, 58], ⟨347, false, (269649/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [64, 3, 103, 104, 63, 82], ⟨578, false, (558891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 77, 41, 25, 109, 54, 97], ⟨236, true, (332/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 10, 33, 96, 98, 90, 87], ⟨368, true, (12289/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 10, 37, 97, 55, 92], ⟨346, true, (25637/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 46, 48, 26, 100, 92, 21], ⟨378, true, (36961/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [65, 10, 96, 49, 3, 23, 37], ⟨367, true, (145719/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (145719/1000000)⟩, ⟨378, true, (36961/200000)⟩, ⟨346, true, (25637/250000)⟩, ⟨368, true, (12289/100000)⟩, ⟨236, true, (332/3125)⟩, ⟨578, false, (558891/1000000)⟩, ⟨347, false, (269649/500000)⟩, ⟨237, true, (28183/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (145719/1000000)⟩, ⟨378, true, (36961/200000)⟩, ⟨346, true, (25637/250000)⟩, ⟨368, true, (12289/100000)⟩, ⟨578, false, (558891/1000000)⟩, ⟨347, false, (269649/500000)⟩, ⟨237, true, (28183/250000)⟩, ⟨567, true, (150653/1000000)⟩, ⟨457, true, (182977/1000000)⟩, ⟨357, true, (129621/500000)⟩, ⟨179, true, (15097/125000)⟩, ⟨146, true, (19317/125000)⟩, ⟨456, true, (101823/1000000)⟩, ⟨136, false, (64323/125000)⟩, ⟨135, false, (70979/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (6403/50000)⟩, ⟨257, true, (4489/31250)⟩, ⟨15, true, (144263/1000000)⟩, ⟨148, true, (10359/31250)⟩, ⟨347, true, (77321/250000)⟩, ⟨247, true, (165377/500000)⟩, ⟨24, true, (217401/500000)⟩, ⟨379, true, (127357/1000000)⟩, ⟨256, true, (139427/1000000)⟩, ⟨157, true, (158221/1000000)⟩, ⟨147, true, (153513/1000000)⟩, ⟨359, true, (198081/1000000)⟩, ⟨235, true, (11423/62500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨45, false, (294156357369/500000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (215406474281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 28, 33, 34, 37, 47, 48, 51, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 97, 98, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 12, 55, 2, 6, 21, 17], ⟨267, true, (6783/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [32, 27, 55, 21, 28, 53, 49], ⟨579, true, (56681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [7, 53, 2, 4, 58, 55, 27], ⟨156, true, (49129/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [8, 54, 3, 5, 30, 55, 1], ⟨569, true, (7187/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [18, 29, 58, 13, 36, 19], ⟨457, false, (319541/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 51, 5, 59, 32, 53, 1], ⟨579, true, (23193/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [35, 50, 7, 60, 37, 63], ⟨347, false, (263781/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [36, 51, 8, 61, 65, 26], ⟨147, true, (80897/500000)⟩⟩]
def state9 : List Endpoint := [⟨147, true, (80897/500000)⟩, ⟨347, false, (263781/500000)⟩, ⟨579, true, (23193/200000)⟩, ⟨457, false, (319541/1000000)⟩, ⟨569, true, (7187/62500)⟩, ⟨156, true, (49129/200000)⟩, ⟨579, true, (56681/500000)⟩, ⟨267, true, (6783/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [12, 51, 55, 15, 36, 14, 71], ⟨236, true, (5561/50000)⟩⟩, ⟨.polynomial 2, [78, 77, 17], ⟨45, true, (368977/1000000)⟩⟩, ⟨.polynomial 56, [79, 76, 2], ⟨14, true, (173897/500000)⟩⟩, ⟨.polynomial 57, [79, 75, 18], ⟨56, true, (336653/1000000)⟩⟩, ⟨.polynomial 58, [73, 36, 24], ⟨245, true, (1337/4000)⟩⟩, ⟨.polynomial 59, [74, 12, 64], ⟨247, true, (14223/40000)⟩⟩, ⟨.polynomial 60, [16, 69, 26], ⟨345, true, (297371/1000000)⟩⟩, ⟨.polynomial 61, [70, 18, 62], ⟨358, true, (30889/100000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (30889/100000)⟩, ⟨345, true, (297371/1000000)⟩, ⟨247, true, (14223/40000)⟩, ⟨245, true, (1337/4000)⟩, ⟨56, true, (336653/1000000)⟩, ⟨14, true, (173897/500000)⟩, ⟨45, true, (368977/1000000)⟩, ⟨236, true, (5561/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [70, 16, 62], ⟨136, true, (331719/1000000)⟩⟩, ⟨.polynomial 3, [71, 18, 61], ⟨138, true, (74161/200000)⟩⟩, ⟨.polynomial 63, [72, 41, 28], ⟨139, true, (341133/1000000)⟩⟩, ⟨.polynomial 64, [30, 69, 64], ⟨148, true, (42567/125000)⟩⟩, ⟨.polynomial 4, [17, 67, 65], ⟨158, true, (86329/200000)⟩⟩, ⟨.polynomial 65, [28, 68, 64], ⟨578, true, (336653/1000000)⟩⟩, ⟨.polynomial 10, [94, 6, 93, 85, 60], ⟨235, true, (11817/62500)⟩⟩, ⟨.polynomial 11, [39, 80, 86, 81, 52], ⟨234, true, (129699/1000000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (129699/1000000)⟩, ⟨235, true, (11817/62500)⟩, ⟨578, true, (336653/1000000)⟩, ⟨158, true, (86329/200000)⟩, ⟨148, true, (42567/125000)⟩, ⟨139, true, (341133/1000000)⟩, ⟨138, true, (74161/200000)⟩, ⟨136, true, (331719/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [14, 85, 94, 11, 66], ⟨456, true, (2103/20000)⟩⟩, ⟨.polynomial 14, [14, 86, 95, 87, 67], ⟨146, true, (77887/500000)⟩⟩, ⟨.polynomial 15, [2, 0, 87, 84, 60], ⟨346, true, (103051/1000000)⟩⟩, ⟨.polynomial 16, [17, 75, 45, 79, 42], ⟨59, true, (9749/62500)⟩⟩, ⟨.polynomial 19, [15, 76, 88, 80, 43], ⟨259, true, (232519/1000000)⟩⟩, ⟨.polynomial 20, [14, 77, 85, 81, 44], ⟨359, true, (268939/1000000)⟩⟩, ⟨.polynomial 21, [46, 22, 92, 84, 61], ⟨127, true, (107623/1000000)⟩⟩, ⟨.polynomial 66, [89, 79, 12, 84, 45], ⟨149, true, (95397/500000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (95397/500000)⟩, ⟨127, true, (107623/1000000)⟩, ⟨359, true, (268939/1000000)⟩, ⟨259, true, (232519/1000000)⟩, ⟨59, true, (9749/62500)⟩, ⟨346, true, (103051/1000000)⟩, ⟨146, true, (77887/500000)⟩, ⟨456, true, (2103/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [90, 76, 86, 12, 61], ⟨147, true, (81611/500000)⟩⟩, ⟨.polynomial 24, [89, 77, 87, 12, 62], ⟨157, true, (80399/500000)⟩⟩, ⟨.polynomial 67, [103, 51, 102, 20, 29], ⟨27, true, (29059/200000)⟩⟩, ⟨.polynomial 68, [104, 1, 103, 2, 30], ⟨17, true, (94303/1000000)⟩⟩, ⟨.polynomial 69, [105, 14, 104, 85, 31], ⟨78, true, (179181/1000000)⟩⟩, ⟨.polynomial 70, [85, 106, 5, 105, 89, 1, 52], ⟨79, true, (114911/1000000)⟩⟩, ⟨.polynomial 71, [86, 14, 19, 25, 8, 100, 52], ⟨249, true, (220297/500000)⟩⟩, ⟨.polynomial 29, [29, 98, 107, 0, 108, 10, 79], ⟨457, true, (23679/125000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (23679/125000)⟩, ⟨249, true, (220297/500000)⟩, ⟨79, true, (114911/1000000)⟩, ⟨78, true, (179181/1000000)⟩, ⟨17, true, (94303/1000000)⟩, ⟨27, true, (29059/200000)⟩, ⟨157, true, (80399/500000)⟩, ⟨147, true, (81611/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨457, true, (23679/125000)⟩, ⟨79, true, (114911/1000000)⟩, ⟨78, true, (179181/1000000)⟩, ⟨17, true, (94303/1000000)⟩, ⟨27, true, (29059/200000)⟩, ⟨157, true, (80399/500000)⟩, ⟨147, true, (81611/500000)⟩, ⟨149, true, (95397/500000)⟩, ⟨127, true, (107623/1000000)⟩, ⟨359, true, (268939/1000000)⟩, ⟨259, true, (232519/1000000)⟩, ⟨59, true, (9749/62500)⟩, ⟨346, true, (103051/1000000)⟩, ⟨146, true, (77887/500000)⟩, ⟨456, true, (2103/20000)⟩, ⟨234, true, (129699/1000000)⟩, ⟨235, true, (11817/62500)⟩, ⟨138, true, (74161/200000)⟩, ⟨136, true, (331719/1000000)⟩, ⟨358, true, (30889/100000)⟩, ⟨247, true, (14223/40000)⟩, ⟨56, true, (336653/1000000)⟩, ⟨45, true, (368977/1000000)⟩, ⟨236, true, (5561/50000)⟩, ⟨347, false, (263781/500000)⟩, ⟨579, true, (23193/200000)⟩, ⟨457, false, (319541/1000000)⟩, ⟨367, true, (145719/1000000)⟩, ⟨578, false, (558891/1000000)⟩, ⟨357, true, (129621/500000)⟩, ⟨179, true, (15097/125000)⟩, ⟨145, false, (153/500)⟩, ⟨24, true, (217401/500000)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨45, false, (294156357369/500000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 26, 28, 30, 31, 33, 34, 35, 40, 44, 49, 50, 55, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [32, 59, 64, 73, 72, 16, 36], ⟨26, true, (273133/1000000)⟩⟩, ⟨.polynomial 32, [65, 30, 56, 17, 21, 60, 37], ⟨267, true, (45313/250000)⟩⟩, ⟨.polynomial 33, [54, 14, 9, 61, 58, 20, 33], ⟨369, true, (95061/500000)⟩⟩, ⟨.polynomial 72, [9, 69, 11, 64, 23, 20, 41], ⟨378, true, (190959/1000000)⟩⟩, ⟨.polynomial 34, [20, 17, 63, 69, 27, 61, 39], ⟨256, true, (73909/500000)⟩⟩, ⟨.polynomial 73, [27, 52, 75, 59, 76, 56, 31], ⟨68, true, (161521/1000000)⟩⟩, ⟨.polynomial 37, [80, 31, 22, 7, 79, 69, 51], ⟨379, true, (138247/1000000)⟩⟩, ⟨.polynomial 38, [6, 79, 71], ⟨24, true, (459133/1000000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (459133/1000000)⟩, ⟨379, true, (138247/1000000)⟩, ⟨68, true, (161521/1000000)⟩, ⟨256, true, (73909/500000)⟩, ⟨378, true, (190959/1000000)⟩, ⟨369, true, (95061/500000)⟩, ⟨267, true, (45313/250000)⟩, ⟨26, true, (273133/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [79, 78, 8], ⟨45, true, (46929/125000)⟩⟩, ⟨.polynomial 40, [80, 12, 15], ⟨14, true, (14021/40000)⟩⟩, ⟨.polynomial 74, [13, 12, 58], ⟨18, true, (91621/250000)⟩⟩, ⟨.polynomial 42, [75, 6, 25], ⟨245, true, (21623/62500)⟩⟩, ⟨.polynomial 43, [76, 10, 67], ⟨247, true, (91813/250000)⟩⟩, ⟨.polynomial 75, [21, 11, 63], ⟨126, true, (611/1600)⟩⟩, ⟨.polynomial 44, [22, 77, 44], ⟨129, true, (321399/1000000)⟩⟩, ⟨.polynomial 45, [27, 74, 29], ⟨345, true, (301201/1000000)⟩⟩]
def state15 : List Endpoint := [⟨345, true, (301201/1000000)⟩, ⟨129, true, (321399/1000000)⟩, ⟨126, true, (611/1600)⟩, ⟨247, true, (91813/250000)⟩, ⟨245, true, (21623/62500)⟩, ⟨18, true, (91621/250000)⟩, ⟨14, true, (14021/40000)⟩, ⟨45, true, (46929/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [28, 43, 71], ⟨347, true, (34177/100000)⟩⟩, ⟨.polynomial 48, [75, 13, 65], ⟨138, true, (376959/1000000)⟩⟩, ⟨.polynomial 49, [31, 72, 67], ⟨148, true, (170887/500000)⟩⟩, ⟨.polynomial 76, [8, 52], ⟨13, true, (31063/200000)⟩⟩, ⟨.polynomial 51, [7, 59], ⟨257, true, (319/2000)⟩⟩, ⟨.polynomial 52, [36], ⟨123, true, (129699/1000000)⟩⟩, ⟨.polynomial 55, [6], ⟨135, false, (698799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [69, 87, 95, 22, 3, 1, 58], ⟨136, false, (256343/500000)⟩⟩]
def state16 : List Endpoint := [⟨136, false, (256343/500000)⟩, ⟨135, false, (698799/1000000)⟩, ⟨123, true, (129699/1000000)⟩, ⟨257, true, (319/2000)⟩, ⟨13, true, (31063/200000)⟩, ⟨148, true, (170887/500000)⟩, ⟨138, true, (376959/1000000)⟩, ⟨347, true, (34177/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 88, 96, 23, 15, 12], ⟨456, true, (107867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [71, 89, 97, 24, 15, 90], ⟨146, true, (78091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [72, 90, 98, 25, 37, 36, 82], ⟨569, true, (123279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [72, 6, 97, 31, 95, 12, 79], ⟨179, true, (63347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [72, 91, 29, 32, 101, 44, 37], ⟨357, true, (56837/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 92, 30, 33, 20, 17, 85], ⟨457, true, (201159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 93, 31, 34, 51, 25, 3], ⟨567, true, (83789/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [72, 1, 101, 102, 105, 46, 47], ⟨237, true, (28497/250000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (28497/250000)⟩, ⟨567, true, (83789/500000)⟩, ⟨457, true, (201159/1000000)⟩, ⟨357, true, (56837/200000)⟩, ⟨179, true, (63347/500000)⟩, ⟨569, true, (123279/1000000)⟩, ⟨146, true, (78091/500000)⟩, ⟨456, true, (107867/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨237, true, (28497/250000)⟩, ⟨567, true, (83789/500000)⟩, ⟨457, true, (201159/1000000)⟩, ⟨357, true, (56837/200000)⟩, ⟨179, true, (63347/500000)⟩, ⟨146, true, (78091/500000)⟩, ⟨456, true, (107867/1000000)⟩, ⟨136, false, (256343/500000)⟩, ⟨135, false, (698799/1000000)⟩, ⟨123, true, (129699/1000000)⟩, ⟨257, true, (319/2000)⟩, ⟨148, true, (170887/500000)⟩, ⟨138, true, (376959/1000000)⟩, ⟨347, true, (34177/100000)⟩, ⟨126, true, (611/1600)⟩, ⟨247, true, (91813/250000)⟩, ⟨24, true, (459133/1000000)⟩, ⟨379, true, (138247/1000000)⟩, ⟨68, true, (161521/1000000)⟩, ⟨256, true, (73909/500000)⟩, ⟨369, true, (95061/500000)⟩, ⟨17, true, (94303/1000000)⟩, ⟨157, true, (80399/500000)⟩, ⟨147, true, (81611/500000)⟩, ⟨127, true, (107623/1000000)⟩, ⟨359, true, (268939/1000000)⟩, ⟨234, true, (129699/1000000)⟩, ⟨235, true, (11817/62500)⟩, ⟨136, true, (331719/1000000)⟩, ⟨358, true, (30889/100000)⟩, ⟨56, true, (336653/1000000)⟩, ⟨347, false, (263781/500000)⟩, ⟨578, false, (558891/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 24, 25, 26, 27, 29, 35, 37, 38, 40, 41, 47, 48, 50, 51, 53, 56, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [41, 51, 18, 30, 74, 27, 66], ⟨236, true, (223/2000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [41, 7, 20, 65, 67, 62, 30], ⟨368, true, (63847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [41, 7, 16, 66, 28, 64], ⟨346, true, (25779/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 26, 27, 18, 69, 64, 15], ⟨378, true, (219811/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [42, 8, 67, 28, 3, 32, 24], ⟨367, true, (84027/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [42, 11, 64, 2, 5, 20, 15], ⟨267, true, (182469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 29, 64, 19, 31, 62, 58], ⟨579, true, (129249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [38, 62, 2, 4, 67, 64, 29], ⟨156, true, (25099/100000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (25099/100000)⟩, ⟨579, true, (129249/1000000)⟩, ⟨267, true, (182469/1000000)⟩, ⟨367, true, (84027/500000)⟩, ⟨378, true, (219811/1000000)⟩, ⟨346, true, (25779/250000)⟩, ⟨368, true, (63847/500000)⟩, ⟨236, true, (223/2000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [39, 63, 3, 5, 33, 64, 1], ⟨569, true, (1311/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [17, 31, 67, 12, 46, 42], ⟨457, false, (314279/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 60, 5, 68, 35, 62, 1], ⟨579, true, (65913/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [45, 59, 7, 69, 73, 22], ⟨147, true, (163417/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [44, 59, 63, 13, 39, 12, 78], ⟨236, true, (56239/500000)⟩⟩, ⟨.polynomial 2, [84, 83, 15], ⟨45, true, (387159/1000000)⟩⟩, ⟨.polynomial 56, [85, 35, 2], ⟨14, true, (1096/3125)⟩⟩, ⟨.polynomial 57, [85, 82, 16], ⟨56, true, (176789/500000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (176789/500000)⟩, ⟨14, true, (1096/3125)⟩, ⟨45, true, (387159/1000000)⟩, ⟨236, true, (56239/500000)⟩, ⟨147, true, (163417/1000000)⟩, ⟨579, true, (65913/500000)⟩, ⟨457, false, (314279/1000000)⟩, ⟨569, true, (1311/10000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [80, 35, 22], ⟨245, true, (69737/200000)⟩⟩, ⟨.polynomial 59, [81, 11, 72], ⟨247, true, (368469/1000000)⟩⟩, ⟨.polynomial 60, [15, 77, 24], ⟨345, true, (303983/1000000)⟩⟩, ⟨.polynomial 61, [78, 17, 70], ⟨358, true, (156847/500000)⟩⟩, ⟨.polynomial 62, [78, 15, 70], ⟨136, true, (177027/500000)⟩⟩, ⟨.polynomial 3, [79, 17, 69], ⟨138, true, (405811/1000000)⟩⟩, ⟨.polynomial 63, [80, 39, 26], ⟨139, true, (357941/1000000)⟩⟩, ⟨.polynomial 64, [28, 77, 72], ⟨148, true, (171091/500000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (171091/500000)⟩, ⟨139, true, (357941/1000000)⟩, ⟨138, true, (405811/1000000)⟩, ⟨136, true, (177027/500000)⟩, ⟨358, true, (156847/500000)⟩, ⟨345, true, (303983/1000000)⟩, ⟨247, true, (368469/1000000)⟩, ⟨245, true, (69737/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [16, 75, 73], ⟨158, true, (43699/100000)⟩⟩, ⟨.polynomial 65, [26, 76, 72], ⟨578, true, (176789/500000)⟩⟩, ⟨.polynomial 10, [100, 6, 99, 92, 68], ⟨235, true, (38017/200000)⟩⟩, ⟨.polynomial 11, [36, 88, 93, 89, 61], ⟨234, true, (129957/1000000)⟩⟩, ⟨.polynomial 13, [14, 92, 100, 11, 74], ⟨456, true, (110027/1000000)⟩⟩, ⟨.polynomial 14, [14, 93, 101, 94, 75], ⟨146, true, (39053/250000)⟩⟩, ⟨.polynomial 15, [2, 0, 94, 92, 69], ⟨346, true, (10317/100000)⟩⟩, ⟨.polynomial 20, [12, 83, 91, 87, 64], ⟨359, true, (270949/1000000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (270949/1000000)⟩, ⟨346, true, (10317/100000)⟩, ⟨146, true, (39053/250000)⟩, ⟨456, true, (110027/1000000)⟩, ⟨234, true, (129957/1000000)⟩, ⟨235, true, (38017/200000)⟩, ⟨578, true, (176789/500000)⟩, ⟨158, true, (43699/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨359, true, (270949/1000000)⟩, ⟨346, true, (10317/100000)⟩, ⟨146, true, (39053/250000)⟩, ⟨456, true, (110027/1000000)⟩, ⟨234, true, (129957/1000000)⟩, ⟨235, true, (38017/200000)⟩, ⟨578, true, (176789/500000)⟩, ⟨158, true, (43699/100000)⟩, ⟨148, true, (171091/500000)⟩, ⟨139, true, (357941/1000000)⟩, ⟨138, true, (405811/1000000)⟩, ⟨136, true, (177027/500000)⟩, ⟨358, true, (156847/500000)⟩, ⟨247, true, (368469/1000000)⟩, ⟨56, true, (176789/500000)⟩, ⟨45, true, (387159/1000000)⟩, ⟨236, true, (56239/500000)⟩, ⟨147, true, (163417/1000000)⟩, ⟨579, true, (65913/500000)⟩, ⟨457, false, (314279/1000000)⟩, ⟨569, true, (1311/10000)⟩, ⟨367, true, (84027/500000)⟩, ⟨357, true, (56837/200000)⟩, ⟨179, true, (63347/500000)⟩, ⟨135, false, (698799/1000000)⟩, ⟨123, true, (129699/1000000)⟩, ⟨257, true, (319/2000)⟩, ⟨24, true, (459133/1000000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 27, 35, 36, 40, 41, 42, 48, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [25, 17, 61, 54, 32], ⟨127, true, (1691/15625)⟩⟩, ⟨.polynomial 66, [59, 49, 10, 54, 25], ⟨149, true, (198793/1000000)⟩⟩, ⟨.polynomial 23, [60, 46, 56, 10, 32], ⟨147, true, (163481/1000000)⟩⟩, ⟨.polynomial 24, [59, 47, 57, 10, 33], ⟨157, true, (161641/1000000)⟩⟩, ⟨.polynomial 67, [71, 30, 70, 17, 23], ⟨27, true, (78117/500000)⟩⟩, ⟨.polynomial 68, [72, 1, 71, 2, 24], ⟨17, true, (6013/62500)⟩⟩, ⟨.polynomial 69, [73, 12, 72, 55, 25], ⟨78, true, (187189/1000000)⟩⟩, ⟨.polynomial 77, [12, 75, 62, 34, 23, 22, 46], ⟨256, true, (149901/1000000)⟩⟩]
def state22 : List Endpoint := [⟨256, true, (149901/1000000)⟩, ⟨78, true, (187189/1000000)⟩, ⟨17, true, (6013/62500)⟩, ⟨27, true, (78117/500000)⟩, ⟨157, true, (161641/1000000)⟩, ⟨147, true, (163481/1000000)⟩, ⟨149, true, (198793/1000000)⟩, ⟨127, true, (1691/15625)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [56, 75, 6, 74, 60, 2, 37], ⟨79, true, (117921/1000000)⟩⟩, ⟨.polynomial 30, [36, 64, 69, 78, 77, 14, 42], ⟨26, true, (4357/15625)⟩⟩, ⟨.polynomial 32, [70, 32, 61, 15, 23, 65, 43], ⟨267, true, (190011/1000000)⟩⟩, ⟨.polynomial 33, [59, 12, 9, 66, 63, 22, 40], ⟨369, true, (199377/1000000)⟩⟩, ⟨.polynomial 73, [27, 55, 78, 62, 79, 59, 31], ⟨68, true, (84803/500000)⟩⟩, ⟨.polynomial 37, [83, 31, 18, 4, 82, 72, 54], ⟨379, true, (141679/1000000)⟩⟩, ⟨.polynomial 38, [4, 82, 74], ⟨24, true, (29053/62500)⟩⟩, ⟨.polynomial 40, [82, 9, 12], ⟨14, true, (352689/1000000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (352689/1000000)⟩, ⟨24, true, (29053/62500)⟩, ⟨379, true, (141679/1000000)⟩, ⟨68, true, (84803/500000)⟩, ⟨369, true, (199377/1000000)⟩, ⟨267, true, (190011/1000000)⟩, ⟨26, true, (4357/15625)⟩, ⟨79, true, (117921/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [10, 9, 60], ⟨18, true, (376397/1000000)⟩⟩, ⟨.polynomial 42, [77, 9, 20], ⟨245, true, (11029/31250)⟩⟩, ⟨.polynomial 43, [78, 7, 69], ⟨247, true, (376011/1000000)⟩⟩, ⟨.polynomial 75, [18, 8, 65], ⟨126, true, (78247/200000)⟩⟩, ⟨.polynomial 44, [19, 79, 43], ⟨129, true, (163959/500000)⟩⟩, ⟨.polynomial 45, [22, 76, 24], ⟨345, true, (306197/1000000)⟩⟩, ⟨.polynomial 46, [23, 43, 73], ⟨347, true, (5691/15625)⟩⟩, ⟨.polynomial 78, [47, 54, 33], ⟨158, false, (705461/1000000)⟩⟩]
def state24 : List Endpoint := [⟨158, false, (705461/1000000)⟩, ⟨347, true, (5691/15625)⟩, ⟨345, true, (306197/1000000)⟩, ⟨129, true, (163959/500000)⟩, ⟨126, true, (78247/200000)⟩, ⟨247, true, (376011/1000000)⟩, ⟨245, true, (11029/31250)⟩, ⟨18, true, (376397/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [26, 74, 69], ⟨148, true, (85553/250000)⟩⟩, ⟨.polynomial 76, [8, 55], ⟨13, true, (39879/250000)⟩⟩, ⟨.polynomial 51, [7, 62], ⟨257, true, (20413/125000)⟩⟩, ⟨.polynomial 52, [31], ⟨123, true, (129957/1000000)⟩⟩, ⟨.polynomial 55, [6], ⟨135, false, (693803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 89, 97, 19, 3, 1, 61], ⟨136, false, (25601/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [72, 90, 98, 20, 45, 12], ⟨456, true, (110661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [73, 91, 99, 21, 15, 92], ⟨146, true, (78253/500000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (78253/500000)⟩, ⟨456, true, (110661/1000000)⟩, ⟨136, false, (25601/50000)⟩, ⟨135, false, (693803/1000000)⟩, ⟨123, true, (129957/1000000)⟩, ⟨257, true, (20413/125000)⟩, ⟨13, true, (39879/250000)⟩, ⟨148, true, (85553/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [73, 5, 98, 27, 96, 11, 80], ⟨179, true, (15957/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [73, 92, 24, 28, 102, 38, 33], ⟨357, true, (143513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 93, 25, 29, 49, 16, 86], ⟨457, true, (12899/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 94, 26, 30, 49, 27, 55], ⟨567, true, (1407/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 83, 23, 50, 106, 41, 98], ⟨236, true, (112631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [74, 43, 30, 103, 107, 42, 99], ⟨237, true, (57333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [74, 7, 30, 98, 100, 95, 50], ⟨368, true, (64233/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 7, 19, 99, 43, 97], ⟨346, true, (6451/62500)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (6451/62500)⟩, ⟨368, true, (64233/500000)⟩, ⟨237, true, (57333/500000)⟩, ⟨236, true, (112631/1000000)⟩, ⟨567, true, (1407/8000)⟩, ⟨457, true, (12899/62500)⟩, ⟨357, true, (143513/500000)⟩, ⟨179, true, (15957/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨346, true, (6451/62500)⟩, ⟨368, true, (64233/500000)⟩, ⟨237, true, (57333/500000)⟩, ⟨236, true, (112631/1000000)⟩, ⟨567, true, (1407/8000)⟩, ⟨457, true, (12899/62500)⟩, ⟨357, true, (143513/500000)⟩, ⟨179, true, (15957/125000)⟩, ⟨146, true, (78253/500000)⟩, ⟨456, true, (110661/1000000)⟩, ⟨136, false, (25601/50000)⟩, ⟨135, false, (693803/1000000)⟩, ⟨123, true, (129957/1000000)⟩, ⟨257, true, (20413/125000)⟩, ⟨148, true, (85553/250000)⟩, ⟨158, false, (705461/1000000)⟩, ⟨347, true, (5691/15625)⟩, ⟨247, true, (376011/1000000)⟩, ⟨24, true, (29053/62500)⟩, ⟨379, true, (141679/1000000)⟩, ⟨369, true, (199377/1000000)⟩, ⟨256, true, (149901/1000000)⟩, ⟨17, true, (6013/62500)⟩, ⟨157, true, (161641/1000000)⟩, ⟨147, true, (163481/1000000)⟩, ⟨127, true, (1691/15625)⟩, ⟨359, true, (270949/1000000)⟩, ⟨235, true, (38017/200000)⟩, ⟨138, true, (405811/1000000)⟩, ⟨136, true, (177027/500000)⟩, ⟨579, true, (65913/500000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 25, 26, 28, 32, 34, 36, 37, 39, 40, 45, 50, 51, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [38, 24, 25, 17, 65, 60, 28], ⟨378, true, (236027/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [38, 8, 63, 26, 4, 30, 21], ⟨367, true, (2732/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [37, 26, 59, 18, 14, 66], ⟨127, true, (1692/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [34, 57, 1, 3, 62, 59, 26], ⟨156, true, (25201/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [35, 58, 2, 4, 30, 59, 34], ⟨569, true, (26393/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [16, 28, 62, 11, 41, 37], ⟨457, false, (19571/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [17, 29, 63, 12, 40, 21], ⟨578, false, (542639/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [17, 56, 5, 64, 33, 58, 2], ⟨579, true, (66199/500000)⟩⟩]
def state27 : List Endpoint := [⟨579, true, (66199/500000)⟩, ⟨578, false, (542639/1000000)⟩, ⟨457, false, (19571/62500)⟩, ⟨569, true, (26393/200000)⟩, ⟨156, true, (25201/100000)⟩, ⟨127, true, (1692/15625)⟩, ⟨367, true, (2732/15625)⟩, ⟨378, true, (236027/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [41, 55, 7, 65, 69, 22], ⟨147, true, (81743/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 55, 59, 13, 36, 11, 74], ⟨236, true, (14169/125000)⟩⟩, ⟨.polynomial 2, [80, 79, 15], ⟨45, true, (6131/15625)⟩⟩, ⟨.polynomial 56, [81, 33, 2], ⟨14, true, (176347/500000)⟩⟩, ⟨.polynomial 57, [81, 78, 16], ⟨56, true, (579/1600)⟩⟩, ⟨.polynomial 58, [76, 34, 22], ⟨245, true, (176781/500000)⟩⟩, ⟨.polynomial 79, [11, 76, 21], ⟨129, true, (20559/62500)⟩⟩, ⟨.polynomial 60, [15, 73, 24], ⟨345, true, (306877/1000000)⟩⟩]
def state28 : List Endpoint := [⟨345, true, (306877/1000000)⟩, ⟨129, true, (20559/62500)⟩, ⟨245, true, (176781/500000)⟩, ⟨56, true, (579/1600)⟩, ⟨14, true, (176347/500000)⟩, ⟨45, true, (6131/15625)⟩, ⟨236, true, (14169/125000)⟩, ⟨147, true, (81743/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [74, 17, 66], ⟨358, true, (157233/500000)⟩⟩, ⟨.polynomial 62, [74, 15, 66], ⟨136, true, (22553/62500)⟩⟩, ⟨.polynomial 3, [75, 17, 65], ⟨138, true, (422027/1000000)⟩⟩, ⟨.polynomial 63, [76, 38, 26], ⟨139, true, (72467/200000)⟩⟩, ⟨.polynomial 64, [28, 73, 68], ⟨148, true, (171253/500000)⟩⟩, ⟨.polynomial 4, [17, 71, 69], ⟨158, true, (43801/100000)⟩⟩, ⟨.polynomial 65, [26, 72, 68], ⟨578, true, (579/1600)⟩⟩, ⟨.polynomial 10, [96, 6, 95, 88, 64], ⟨235, true, (23781/125000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (23781/125000)⟩, ⟨578, true, (579/1600)⟩, ⟨158, true, (43801/100000)⟩, ⟨148, true, (171253/500000)⟩, ⟨139, true, (72467/200000)⟩, ⟨138, true, (422027/1000000)⟩, ⟨136, true, (22553/62500)⟩, ⟨358, true, (157233/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 11, [36, 84, 89, 85, 57], ⟨234, true, (64999/500000)⟩⟩, ⟨.polynomial 13, [14, 88, 96, 11, 70], ⟨456, true, (111537/1000000)⟩⟩, ⟨.polynomial 14, [14, 89, 97, 90, 71], ⟨146, true, (156507/1000000)⟩⟩, ⟨.polynomial 15, [2, 0, 90, 88, 65], ⟨346, true, (12903/125000)⟩⟩, ⟨.polynomial 20, [12, 79, 87, 83, 60], ⟨359, true, (67957/250000)⟩⟩, ⟨.polynomial 66, [90, 80, 9, 85, 40], ⟨149, true, (10077/50000)⟩⟩, ⟨.polynomial 23, [91, 77, 87, 9, 63], ⟨147, true, (40883/250000)⟩⟩, ⟨.polynomial 24, [90, 78, 88, 9, 64], ⟨157, true, (80901/500000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (80901/500000)⟩, ⟨147, true, (40883/250000)⟩, ⟨149, true, (10077/50000)⟩, ⟨359, true, (67957/250000)⟩, ⟨346, true, (12903/125000)⟩, ⟨146, true, (156507/1000000)⟩, ⟨456, true, (111537/1000000)⟩, ⟨234, true, (64999/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨157, true, (80901/500000)⟩, ⟨147, true, (40883/250000)⟩, ⟨149, true, (10077/50000)⟩, ⟨359, true, (67957/250000)⟩, ⟨346, true, (12903/125000)⟩, ⟨146, true, (156507/1000000)⟩, ⟨456, true, (111537/1000000)⟩, ⟨234, true, (64999/500000)⟩, ⟨235, true, (23781/125000)⟩, ⟨578, true, (579/1600)⟩, ⟨138, true, (422027/1000000)⟩, ⟨136, true, (22553/62500)⟩, ⟨129, true, (20559/62500)⟩, ⟨56, true, (579/1600)⟩, ⟨45, true, (6131/15625)⟩, ⟨236, true, (14169/125000)⟩, ⟨579, true, (66199/500000)⟩, ⟨457, false, (19571/62500)⟩, ⟨569, true, (26393/200000)⟩, ⟨127, true, (1692/15625)⟩, ⟨357, true, (143513/500000)⟩, ⟨135, false, (693803/1000000)⟩, ⟨257, true, (20413/125000)⟩, ⟨247, true, (376011/1000000)⟩, ⟨24, true, (29053/62500)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 19, 21, 22, 24, 26, 27, 29, 38, 43, 45, 49, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 67, [64, 22, 63, 23, 17], ⟨27, true, (80087/500000)⟩⟩, ⟨.polynomial 68, [65, 1, 64, 2, 18], ⟨17, true, (48311/500000)⟩⟩, ⟨.polynomial 69, [66, 11, 65, 48, 19], ⟨78, true, (190337/1000000)⟩⟩, ⟨.polynomial 77, [11, 68, 55, 27, 18, 17, 39], ⟨256, true, (4751/31250)⟩⟩, ⟨.polynomial 70, [49, 68, 6, 67, 53, 2, 30], ⟨79, true, (59441/500000)⟩⟩, ⟨.polynomial 30, [29, 57, 62, 71, 70, 13, 35], ⟨26, true, (280173/1000000)⟩⟩, ⟨.polynomial 32, [63, 26, 54, 14, 29, 58, 36], ⟨267, true, (192389/1000000)⟩⟩, ⟨.polynomial 33, [52, 11, 9, 59, 56, 18, 33], ⟨369, true, (202293/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (202293/1000000)⟩, ⟨267, true, (192389/1000000)⟩, ⟨26, true, (280173/1000000)⟩, ⟨79, true, (59441/500000)⟩, ⟨256, true, (4751/31250)⟩, ⟨78, true, (190337/1000000)⟩, ⟨17, true, (48311/500000)⟩, ⟨27, true, (80087/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 37, [75, 24, 16, 3, 74, 64, 46], ⟨379, true, (35521/250000)⟩⟩, ⟨.polynomial 38, [3, 74, 66], ⟨24, true, (466173/1000000)⟩⟩, ⟨.polynomial 40, [74, 8, 11], ⟨14, true, (176577/500000)⟩⟩, ⟨.polynomial 74, [9, 8, 52], ⟨18, true, (379959/1000000)⟩⟩, ⟨.polynomial 42, [69, 8, 18], ⟨245, true, (356569/1000000)⟩⟩, ⟨.polynomial 43, [70, 6, 61], ⟨247, true, (378389/1000000)⟩⟩, ⟨.polynomial 75, [33, 7, 57], ⟨126, true, (393677/1000000)⟩⟩, ⟨.polynomial 45, [19, 67, 21], ⟨345, true, (307761/1000000)⟩⟩]
def state32 : List Endpoint := [⟨345, true, (307761/1000000)⟩, ⟨126, true, (393677/1000000)⟩, ⟨247, true, (378389/1000000)⟩, ⟨245, true, (356569/1000000)⟩, ⟨18, true, (379959/1000000)⟩, ⟨14, true, (176577/500000)⟩, ⟨24, true, (466173/1000000)⟩, ⟨379, true, (35521/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 78, [37, 44, 26], ⟨158, false, (684249/1000000)⟩⟩, ⟨.polynomial 49, [22, 64, 59], ⟨148, true, (342507/1000000)⟩⟩, ⟨.polynomial 76, [6, 45], ⟨13, true, (80513/500000)⟩⟩, ⟨.polynomial 51, [5, 52], ⟨257, true, (10271/62500)⟩⟩, ⟨.polynomial 52, [27], ⟨123, true, (64999/500000)⟩⟩, ⟨.polynomial 55, [5], ⟨135, false, (692239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [61, 79, 87, 16, 3, 1, 51], ⟨136, false, (127947/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [62, 80, 88, 17, 37, 10], ⟨456, true, (111987/1000000)⟩⟩]
def state33 : List Endpoint := [⟨456, true, (111987/1000000)⟩, ⟨136, false, (127947/250000)⟩, ⟨135, false, (692239/1000000)⟩, ⟨123, true, (64999/500000)⟩, ⟨257, true, (10271/62500)⟩, ⟨13, true, (80513/500000)⟩, ⟨148, true, (342507/1000000)⟩, ⟨158, false, (684249/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [63, 81, 89, 18, 13, 82], ⟨146, true, (4893/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [63, 5, 88, 24, 86, 37, 70], ⟨179, true, (127807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [63, 82, 21, 25, 92, 34, 29], ⟨357, true, (288007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [64, 83, 22, 26, 41, 14, 76], ⟨457, true, (52167/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [65, 84, 23, 27, 41, 24, 46], ⟨567, true, (178421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [63, 38, 26, 92, 96, 37, 88], ⟨237, true, (115067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 5, 15, 87, 37, 85], ⟨346, true, (20647/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 6, 16, 88, 90, 85, 41], ⟨368, true, (130209/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (130209/1000000)⟩, ⟨346, true, (20647/200000)⟩, ⟨237, true, (115067/1000000)⟩, ⟨567, true, (178421/1000000)⟩, ⟨457, true, (52167/250000)⟩, ⟨357, true, (288007/1000000)⟩, ⟨179, true, (127807/1000000)⟩, ⟨146, true, (4893/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 33, 51, 18, 91, 86, 42], ⟨378, true, (244393/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 7, 89, 52, 48, 44, 25], ⟨367, true, (44287/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [59, 82, 0, 3, 87, 84, 34], ⟨156, true, (25229/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [60, 83, 1, 4, 38, 84, 51], ⟨569, true, (132233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [14, 36, 87, 9, 66, 62], ⟨457, false, (312761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [15, 37, 88, 10, 65, 20], ⟨578, false, (528799/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 81, 4, 89, 41, 83, 2], ⟨579, true, (1061/8000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [66, 80, 6, 90, 94, 21], ⟨147, true, (163533/1000000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (163533/1000000)⟩, ⟨579, true, (1061/8000)⟩, ⟨578, false, (528799/1000000)⟩, ⟨457, false, (312761/1000000)⟩, ⟨569, true, (132233/1000000)⟩, ⟨156, true, (25229/100000)⟩, ⟨367, true, (44287/250000)⟩, ⟨378, true, (244393/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨147, true, (163533/1000000)⟩, ⟨579, true, (1061/8000)⟩, ⟨578, false, (528799/1000000)⟩, ⟨457, false, (312761/1000000)⟩, ⟨569, true, (132233/1000000)⟩, ⟨156, true, (25229/100000)⟩, ⟨367, true, (44287/250000)⟩, ⟨378, true, (244393/1000000)⟩, ⟨368, true, (130209/1000000)⟩, ⟨346, true, (20647/200000)⟩, ⟨237, true, (115067/1000000)⟩, ⟨567, true, (178421/1000000)⟩, ⟨457, true, (52167/250000)⟩, ⟨357, true, (288007/1000000)⟩, ⟨179, true, (127807/1000000)⟩, ⟨146, true, (4893/31250)⟩, ⟨456, true, (111987/1000000)⟩, ⟨135, false, (692239/1000000)⟩, ⟨123, true, (64999/500000)⟩, ⟨257, true, (10271/62500)⟩, ⟨247, true, (378389/1000000)⟩, ⟨24, true, (466173/1000000)⟩, ⟨379, true, (35521/250000)⟩, ⟨256, true, (4751/31250)⟩, ⟨235, true, (23781/125000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 26, 30, 31, 36, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 40, 44, 11, 24, 10, 59], ⟨236, true, (113983/1000000)⟩⟩, ⟨.polynomial 2, [65, 64, 13], ⟨45, true, (98667/250000)⟩⟩, ⟨.polynomial 57, [65, 62, 13], ⟨56, true, (364421/1000000)⟩⟩, ⟨.polynomial 58, [60, 26, 19], ⟨245, true, (357019/1000000)⟩⟩, ⟨.polynomial 60, [13, 56, 20], ⟨345, true, (154111/500000)⟩⟩, ⟨.polynomial 61, [57, 13, 49], ⟨358, true, (316209/1000000)⟩⟩, ⟨.polynomial 62, [57, 12, 49], ⟨136, true, (90787/250000)⟩⟩, ⟨.polynomial 3, [58, 14, 48], ⟨138, true, (430393/1000000)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (430393/1000000)⟩, ⟨136, true, (90787/250000)⟩, ⟨358, true, (316209/1000000)⟩, ⟨345, true, (154111/500000)⟩, ⟨245, true, (357019/1000000)⟩, ⟨56, true, (364421/1000000)⟩, ⟨45, true, (98667/250000)⟩, ⟨236, true, (113983/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [59, 30, 22], ⟨139, true, (362891/1000000)⟩⟩, ⟨.polynomial 64, [24, 56, 51], ⟨148, true, (21411/62500)⟩⟩, ⟨.polynomial 4, [15, 54, 52], ⟨158, true, (43829/100000)⟩⟩, ⟨.polynomial 65, [22, 55, 51], ⟨578, true, (364421/1000000)⟩⟩, ⟨.polynomial 10, [79, 6, 78, 71, 47], ⟨235, true, (23827/125000)⟩⟩, ⟨.polynomial 11, [31, 67, 72, 68, 40], ⟨234, true, (32501/250000)⟩⟩, ⟨.polynomial 13, [12, 71, 79, 10, 53], ⟨456, true, (28099/250000)⟩⟩, ⟨.polynomial 15, [1, 30, 72, 70, 47], ⟨346, true, (25809/250000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (25809/250000)⟩, ⟨456, true, (28099/250000)⟩, ⟨234, true, (32501/250000)⟩, ⟨235, true, (23827/125000)⟩, ⟨578, true, (364421/1000000)⟩, ⟨158, true, (43829/100000)⟩, ⟨148, true, (21411/62500)⟩, ⟨139, true, (362891/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [11, 61, 69, 65, 42], ⟨359, true, (272237/1000000)⟩⟩, ⟨.polynomial 21, [35, 17, 75, 68, 46], ⟨127, true, (21661/200000)⟩⟩, ⟨.polynomial 66, [73, 63, 9, 68, 35], ⟨149, true, (202163/1000000)⟩⟩, ⟨.polynomial 23, [74, 60, 70, 9, 46], ⟨147, true, (163543/1000000)⟩⟩, ⟨.polynomial 24, [73, 61, 71, 9, 47], ⟨157, true, (80923/500000)⟩⟩, ⟨.polynomial 67, [85, 40, 84, 41, 24], ⟨27, true, (8069/50000)⟩⟩, ⟨.polynomial 68, [86, 1, 85, 2, 25], ⟨17, true, (48377/500000)⟩⟩, ⟨.polynomial 69, [87, 11, 86, 69, 26], ⟨78, true, (95661/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (95661/500000)⟩, ⟨17, true, (48377/500000)⟩, ⟨27, true, (8069/50000)⟩, ⟨157, true, (80923/500000)⟩, ⟨147, true, (163543/1000000)⟩, ⟨149, true, (202163/1000000)⟩, ⟨127, true, (21661/200000)⟩, ⟨359, true, (272237/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [11, 89, 76, 45, 23, 22, 60], ⟨256, true, (4781/31250)⟩⟩, ⟨.polynomial 70, [70, 89, 6, 88, 74, 2, 51], ⟨79, true, (14889/125000)⟩⟩, ⟨.polynomial 30, [47, 78, 83, 92, 91, 13, 56], ⟨26, true, (56111/200000)⟩⟩, ⟨.polynomial 32, [84, 40, 75, 14, 47, 79, 57], ⟨267, true, (193229/1000000)⟩⟩, ⟨.polynomial 33, [73, 12, 9, 80, 77, 21, 54], ⟨369, true, (40637/200000)⟩⟩, ⟨.polynomial 37, [96, 30, 16, 3, 95, 85, 67], ⟨379, true, (8891/62500)⟩⟩, ⟨.polynomial 38, [3, 95, 87], ⟨24, true, (93311/200000)⟩⟩, ⟨.polynomial 40, [95, 8, 11], ⟨14, true, (353297/1000000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (353297/1000000)⟩, ⟨24, true, (93311/200000)⟩, ⟨379, true, (8891/62500)⟩, ⟨369, true, (40637/200000)⟩, ⟨267, true, (193229/1000000)⟩, ⟨26, true, (56111/200000)⟩, ⟨79, true, (14889/125000)⟩, ⟨256, true, (4781/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 74, [9, 8, 73], ⟨18, true, (95269/250000)⟩⟩, ⟨.polynomial 42, [90, 8, 18], ⟨245, true, (89597/250000)⟩⟩, ⟨.polynomial 43, [91, 6, 82], ⟨247, true, (379229/1000000)⟩⟩, ⟨.polynomial 75, [17, 7, 78], ⟨126, true, (197267/500000)⟩⟩, ⟨.polynomial 44, [18, 92, 50], ⟨129, true, (41139/125000)⟩⟩, ⟨.polynomial 45, [21, 89, 22], ⟨345, true, (38579/125000)⟩⟩, ⟨.polynomial 46, [22, 44, 86], ⟨347, true, (46673/125000)⟩⟩, ⟨.polynomial 78, [56, 67, 31], ⟨158, false, (674319/1000000)⟩⟩]
def state40 : List Endpoint := [⟨158, false, (674319/1000000)⟩, ⟨347, true, (46673/125000)⟩, ⟨345, true, (38579/125000)⟩, ⟨129, true, (41139/125000)⟩, ⟨126, true, (197267/500000)⟩, ⟨247, true, (379229/1000000)⟩, ⟨245, true, (89597/250000)⟩, ⟨18, true, (95269/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨158, false, (674319/1000000)⟩, ⟨347, true, (46673/125000)⟩, ⟨345, true, (38579/125000)⟩, ⟨129, true, (41139/125000)⟩, ⟨126, true, (197267/500000)⟩, ⟨247, true, (379229/1000000)⟩, ⟨245, true, (89597/250000)⟩, ⟨18, true, (95269/250000)⟩, ⟨14, true, (353297/1000000)⟩, ⟨24, true, (93311/200000)⟩, ⟨379, true, (8891/62500)⟩, ⟨369, true, (40637/200000)⟩, ⟨26, true, (56111/200000)⟩, ⟨79, true, (14889/125000)⟩, ⟨256, true, (4781/31250)⟩, ⟨78, true, (95661/500000)⟩, ⟨27, true, (8069/50000)⟩, ⟨157, true, (80923/500000)⟩, ⟨147, true, (163543/1000000)⟩, ⟨127, true, (21661/200000)⟩, ⟨359, true, (272237/1000000)⟩, ⟨234, true, (32501/250000)⟩, ⟨235, true, (23827/125000)⟩, ⟨578, true, (364421/1000000)⟩, ⟨138, true, (430393/1000000)⟩, ⟨136, true, (90787/250000)⟩, ⟨56, true, (364421/1000000)⟩, ⟨45, true, (98667/250000)⟩, ⟨236, true, (113983/1000000)⟩, ⟨579, true, (1061/8000)⟩, ⟨569, true, (132233/1000000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 23, 26, 27, 28, 32, 33, 37, 38, 39, 41, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 76, [7, 33], ⟨13, true, (161499/1000000)⟩⟩, ⟨.polynomial 51, [6, 40], ⟨257, true, (164701/1000000)⟩⟩, ⟨.polynomial 52, [23], ⟨123, true, (32501/250000)⟩⟩, ⟨.polynomial 55, [5], ⟨135, false, (86421/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [49, 67, 75, 16, 3, 1, 39], ⟨136, false, (127929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [50, 68, 76, 17, 32, 11], ⟨456, true, (563/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [51, 69, 77, 18, 14, 70], ⟨146, true, (156597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [51, 5, 76, 23, 74, 10, 58], ⟨179, true, (15979/125000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (15979/125000)⟩, ⟨146, true, (156597/1000000)⟩, ⟨456, true, (563/5000)⟩, ⟨136, false, (127929/250000)⟩, ⟨135, false, (86421/125000)⟩, ⟨123, true, (32501/250000)⟩, ⟨257, true, (164701/1000000)⟩, ⟨13, true, (161499/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [51, 70, 21, 24, 80, 30, 28], ⟨357, true, (288513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [52, 71, 22, 25, 36, 15, 64], ⟨457, true, (1677/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [53, 72, 23, 26, 36, 24, 40], ⟨567, true, (179273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 34, 26, 80, 84, 33, 76], ⟨237, true, (23053/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 5, 16, 75, 33, 73], ⟨346, true, (103239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 6, 17, 76, 78, 73, 37], ⟨368, true, (26231/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 32, 33, 19, 79, 74, 38], ⟨378, true, (248587/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [52, 7, 77, 34, 43, 40, 26], ⟨367, true, (178141/1000000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (178141/1000000)⟩, ⟨378, true, (248587/1000000)⟩, ⟨368, true, (26231/200000)⟩, ⟨346, true, (103239/1000000)⟩, ⟨237, true, (23053/200000)⟩, ⟨567, true, (179273/1000000)⟩, ⟨457, true, (1677/8000)⟩, ⟨357, true, (288513/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 34, 73, 17, 13, 80], ⟨127, true, (27077/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [48, 71, 1, 4, 76, 73, 34], ⟨156, true, (126199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [49, 72, 2, 5, 38, 73, 47], ⟨569, true, (2647/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [15, 36, 76, 10, 55, 51], ⟨457, false, (312557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [16, 37, 77, 11, 54, 20], ⟨578, false, (130579/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 70, 5, 78, 41, 72, 2], ⟨579, true, (66363/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [1, 68, 72, 11, 44, 10, 87], ⟨236, true, (22869/200000)⟩⟩, ⟨.polynomial 2, [93, 92, 13], ⟨45, true, (633/1600)⟩⟩]
def state43 : List Endpoint := [⟨45, true, (633/1600)⟩, ⟨236, true, (22869/200000)⟩, ⟨579, true, (66363/500000)⟩, ⟨578, false, (130579/250000)⟩, ⟨457, false, (312557/1000000)⟩, ⟨569, true, (2647/20000)⟩, ⟨156, true, (126199/500000)⟩, ⟨127, true, (27077/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨45, true, (633/1600)⟩, ⟨236, true, (22869/200000)⟩, ⟨579, true, (66363/500000)⟩, ⟨457, false, (312557/1000000)⟩, ⟨569, true, (2647/20000)⟩, ⟨156, true, (126199/500000)⟩, ⟨127, true, (27077/250000)⟩, ⟨367, true, (178141/1000000)⟩, ⟨378, true, (248587/1000000)⟩, ⟨368, true, (26231/200000)⟩, ⟨346, true, (103239/1000000)⟩, ⟨567, true, (179273/1000000)⟩, ⟨357, true, (288513/1000000)⟩, ⟨179, true, (15979/125000)⟩, ⟨146, true, (156597/1000000)⟩, ⟨456, true, (563/5000)⟩, ⟨135, false, (86421/125000)⟩, ⟨123, true, (32501/250000)⟩, ⟨257, true, (164701/1000000)⟩, ⟨247, true, (379229/1000000)⟩, ⟨24, true, (93311/200000)⟩, ⟨379, true, (8891/62500)⟩, ⟨256, true, (4781/31250)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 29, 33, 34, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [61, 58, 11], ⟨56, true, (365273/1000000)⟩⟩, ⟨.polynomial 58, [56, 23, 16], ⟨245, true, (5603/15625)⟩⟩, ⟨.polynomial 79, [8, 56, 15], ⟨129, true, (16457/50000)⟩⟩, ⟨.polynomial 60, [13, 53, 18], ⟨345, true, (308839/1000000)⟩⟩, ⟨.polynomial 61, [54, 13, 46], ⟨358, true, (63431/200000)⟩⟩, ⟨.polynomial 62, [54, 12, 46], ⟨136, true, (364141/1000000)⟩⟩, ⟨.polynomial 3, [55, 14, 45], ⟨138, true, (434587/1000000)⟩⟩, ⟨.polynomial 63, [56, 28, 20], ⟨139, true, (22693/62500)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (22693/62500)⟩, ⟨138, true, (434587/1000000)⟩, ⟨136, true, (364141/1000000)⟩, ⟨358, true, (63431/200000)⟩, ⟨345, true, (308839/1000000)⟩, ⟨129, true, (16457/50000)⟩, ⟨245, true, (5603/15625)⟩, ⟨56, true, (365273/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [22, 53, 48], ⟨148, true, (342597/1000000)⟩⟩, ⟨.polynomial 4, [14, 51, 49], ⟨158, true, (219199/500000)⟩⟩, ⟨.polynomial 65, [21, 52, 48], ⟨578, true, (365273/1000000)⟩⟩, ⟨.polynomial 10, [76, 6, 75, 68, 44], ⟨235, true, (38163/200000)⟩⟩, ⟨.polynomial 11, [29, 64, 69, 65, 37], ⟨234, true, (26001/200000)⟩⟩, ⟨.polynomial 13, [13, 68, 76, 11, 50], ⟨456, true, (56387/500000)⟩⟩, ⟨.polynomial 20, [10, 57, 65, 61, 38], ⟨359, true, (34053/125000)⟩⟩, ⟨.polynomial 66, [68, 58, 7, 63, 31], ⟨149, true, (202477/1000000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (202477/1000000)⟩, ⟨359, true, (34053/125000)⟩, ⟨456, true, (56387/500000)⟩, ⟨234, true, (26001/200000)⟩, ⟨235, true, (38163/200000)⟩, ⟨578, true, (365273/1000000)⟩, ⟨158, true, (219199/500000)⟩, ⟨148, true, (342597/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [69, 55, 65, 7, 41], ⟨147, true, (163547/1000000)⟩⟩, ⟨.polynomial 24, [68, 56, 66, 7, 42], ⟨157, true, (161863/1000000)⟩⟩, ⟨.polynomial 67, [80, 36, 79, 37, 21], ⟨27, true, (40461/250000)⟩⟩, ⟨.polynomial 68, [81, 1, 80, 2, 22], ⟨17, true, (12103/125000)⟩⟩, ⟨.polynomial 69, [82, 9, 81, 64, 23], ⟨78, true, (1917/10000)⟩⟩, ⟨.polynomial 77, [9, 84, 71, 41, 22, 21, 55], ⟨256, true, (76717/500000)⟩⟩, ⟨.polynomial 70, [65, 84, 6, 83, 69, 2, 46], ⟨79, true, (29807/250000)⟩⟩, ⟨.polynomial 30, [43, 73, 78, 87, 86, 11, 51], ⟨26, true, (140343/500000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (140343/500000)⟩, ⟨79, true, (29807/250000)⟩, ⟨256, true, (76717/500000)⟩, ⟨78, true, (1917/10000)⟩, ⟨17, true, (12103/125000)⟩, ⟨27, true, (40461/250000)⟩, ⟨157, true, (161863/1000000)⟩, ⟨147, true, (163547/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [79, 36, 70, 12, 43, 74, 52], ⟨267, true, (96789/500000)⟩⟩, ⟨.polynomial 33, [68, 35, 9, 75, 72, 19, 49], ⟨369, true, (203583/1000000)⟩⟩, ⟨.polynomial 37, [91, 28, 14, 3, 90, 80, 62], ⟨379, true, (17793/125000)⟩⟩, ⟨.polynomial 38, [3, 90, 82], ⟨24, true, (233343/500000)⟩⟩, ⟨.polynomial 40, [90, 8, 11], ⟨14, true, (353371/1000000)⟩⟩, ⟨.polynomial 74, [9, 8, 68], ⟨18, true, (95381/250000)⟩⟩, ⟨.polynomial 42, [85, 8, 16], ⟨245, true, (44901/125000)⟩⟩, ⟨.polynomial 43, [86, 6, 77], ⟨247, true, (189789/500000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (189789/500000)⟩, ⟨245, true, (44901/125000)⟩, ⟨18, true, (95381/250000)⟩, ⟨14, true, (353371/1000000)⟩, ⟨24, true, (233343/500000)⟩, ⟨379, true, (17793/125000)⟩, ⟨369, true, (203583/1000000)⟩, ⟨267, true, (96789/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [38, 7, 73], ⟨126, true, (197443/500000)⟩⟩, ⟨.polynomial 45, [43, 83, 19], ⟨345, true, (309013/1000000)⟩⟩, ⟨.polynomial 78, [50, 60, 27], ⟨158, false, (334627/500000)⟩⟩, ⟨.polynomial 76, [5, 60], ⟨13, true, (161689/1000000)⟩⟩, ⟨.polynomial 51, [4, 67], ⟨257, true, (164853/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨123, true, (26001/200000)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (690987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [76, 94, 102, 15, 3, 1, 66], ⟨136, false, (63961/125000)⟩⟩]
def state48 : List Endpoint := [⟨136, false, (63961/125000)⟩, ⟨135, false, (690987/1000000)⟩, ⟨123, true, (26001/200000)⟩, ⟨257, true, (164853/1000000)⟩, ⟨13, true, (161689/1000000)⟩, ⟨158, false, (334627/500000)⟩, ⟨345, true, (309013/1000000)⟩, ⟨126, true, (197443/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [77, 95, 103, 16, 40, 9], ⟨456, true, (56433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [78, 96, 104, 17, 12, 97], ⟨146, true, (2447/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [78, 5, 103, 23, 101, 39, 85], ⟨179, true, (31959/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 97, 20, 24, 107, 31, 28], ⟨357, true, (144373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [79, 98, 21, 25, 44, 13, 91], ⟨457, true, (4201/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [80, 99, 22, 26, 44, 23, 49], ⟨567, true, (44901/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 35, 25, 107, 111, 34, 103], ⟨237, true, (23071/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 5, 14, 102, 34, 100], ⟨346, true, (103241/1000000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (103241/1000000)⟩, ⟨237, true, (23071/200000)⟩, ⟨567, true, (44901/250000)⟩, ⟨457, true, (4201/20000)⟩, ⟨357, true, (144373/500000)⟩, ⟨179, true, (31959/250000)⟩, ⟨146, true, (2447/15625)⟩, ⟨456, true, (56433/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨346, true, (103241/1000000)⟩, ⟨237, true, (23071/200000)⟩, ⟨567, true, (44901/250000)⟩, ⟨457, true, (4201/20000)⟩, ⟨357, true, (144373/500000)⟩, ⟨179, true, (31959/250000)⟩, ⟨146, true, (2447/15625)⟩, ⟨456, true, (56433/500000)⟩, ⟨136, false, (63961/125000)⟩, ⟨135, false, (690987/1000000)⟩, ⟨123, true, (26001/200000)⟩, ⟨257, true, (164853/1000000)⟩, ⟨158, false, (334627/500000)⟩, ⟨126, true, (197443/500000)⟩, ⟨247, true, (189789/500000)⟩, ⟨24, true, (233343/500000)⟩, ⟨379, true, (17793/125000)⟩, ⟨369, true, (203583/1000000)⟩, ⟨256, true, (76717/500000)⟩, ⟨157, true, (161863/1000000)⟩, ⟨147, true, (163547/1000000)⟩, ⟨359, true, (34053/125000)⟩, ⟨234, true, (26001/200000)⟩, ⟨235, true, (38163/200000)⟩, ⟨138, true, (434587/1000000)⟩, ⟨136, true, (364141/1000000)⟩, ⟨236, true, (22869/200000)⟩, ⟨579, true, (66363/500000)⟩, ⟨127, true, (27077/250000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 20, 21, 22, 26, 30, 31, 33, 35, 36, 41, 42, 49, 50, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 6, 13, 61, 63, 58, 24], ⟨368, true, (131629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [37, 21, 29, 15, 64, 59, 25], ⟨378, true, (125333/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [37, 7, 62, 30, 28, 27, 19], ⟨367, true, (89313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [32, 55, 0, 3, 60, 57, 22], ⟨156, true, (7889/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [33, 56, 1, 4, 25, 57, 31], ⟨569, true, (132403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [14, 24, 60, 9, 39, 35], ⟨457, false, (156233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [15, 25, 61, 10, 38, 18], ⟨578, false, (519029/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [15, 54, 4, 62, 28, 56, 2], ⟨579, true, (33193/250000)⟩⟩]
def state50 : List Endpoint := [⟨579, true, (33193/250000)⟩, ⟨578, false, (519029/1000000)⟩, ⟨457, false, (156233/500000)⟩, ⟨569, true, (132403/1000000)⟩, ⟨156, true, (7889/31250)⟩, ⟨367, true, (89313/500000)⟩, ⟨378, true, (125333/500000)⟩, ⟨368, true, (131629/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [1, 52, 56, 10, 31, 9, 71], ⟨236, true, (28633/250000)⟩⟩, ⟨.polynomial 2, [77, 76, 12], ⟨45, true, (7921/20000)⟩⟩, ⟨.polynomial 57, [77, 74, 12], ⟨56, true, (91401/250000)⟩⟩, ⟨.polynomial 58, [72, 29, 18], ⟨245, true, (3593/10000)⟩⟩, ⟨.polynomial 79, [40, 72, 17], ⟨129, true, (41143/125000)⟩⟩, ⟨.polynomial 60, [13, 69, 20], ⟨345, true, (309107/1000000)⟩⟩, ⟨.polynomial 80, [14, 11, 66], ⟨347, true, (374867/1000000)⟩⟩, ⟨.polynomial 61, [71, 14, 63], ⟨358, true, (317629/1000000)⟩⟩]
def state51 : List Endpoint := [⟨358, true, (317629/1000000)⟩, ⟨347, true, (374867/1000000)⟩, ⟨345, true, (309107/1000000)⟩, ⟨129, true, (41143/125000)⟩, ⟨245, true, (3593/10000)⟩, ⟨56, true, (91401/250000)⟩, ⟨45, true, (7921/20000)⟩, ⟨236, true, (28633/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [71, 13, 63], ⟨136, true, (182313/500000)⟩⟩, ⟨.polynomial 3, [72, 15, 62], ⟨138, true, (218333/500000)⟩⟩, ⟨.polynomial 63, [73, 34, 23], ⟨139, true, (18159/50000)⟩⟩, ⟨.polynomial 64, [25, 70, 65], ⟨148, true, (21413/62500)⟩⟩, ⟨.polynomial 4, [16, 68, 66], ⟨158, true, (27403/62500)⟩⟩, ⟨.polynomial 65, [23, 69, 65], ⟨578, true, (91401/250000)⟩⟩, ⟨.polynomial 10, [93, 6, 92, 85, 61], ⟨235, true, (38183/200000)⟩⟩, ⟨.polynomial 13, [13, 84, 92, 11, 66], ⟨456, true, (112943/1000000)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (112943/1000000)⟩, ⟨235, true, (38183/200000)⟩, ⟨578, true, (91401/250000)⟩, ⟨158, true, (27403/62500)⟩, ⟨148, true, (21413/62500)⟩, ⟨139, true, (18159/50000)⟩, ⟨138, true, (218333/500000)⟩, ⟨136, true, (182313/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 20, [10, 73, 81, 77, 54], ⟨359, true, (136253/500000)⟩⟩, ⟨.polynomial 66, [84, 74, 6, 79, 34], ⟨149, true, (25327/125000)⟩⟩, ⟨.polynomial 23, [85, 71, 81, 6, 57], ⟨147, true, (40887/250000)⟩⟩, ⟨.polynomial 24, [84, 72, 82, 6, 58], ⟨157, true, (161871/1000000)⟩⟩, ⟨.polynomial 67, [96, 39, 95, 42, 22], ⟨27, true, (4051/25000)⟩⟩, ⟨.polynomial 68, [97, 1, 96, 2, 23], ⟨17, true, (19371/200000)⟩⟩, ⟨.polynomial 69, [98, 8, 97, 80, 24], ⟨78, true, (38371/200000)⟩⟩, ⟨.polynomial 77, [8, 100, 87, 46, 22, 21, 71], ⟨256, true, (76821/500000)⟩⟩]
def state53 : List Endpoint := [⟨256, true, (76821/500000)⟩, ⟨78, true, (38371/200000)⟩, ⟨17, true, (19371/200000)⟩, ⟨27, true, (4051/25000)⟩, ⟨157, true, (161871/1000000)⟩, ⟨147, true, (40887/250000)⟩, ⟨149, true, (25327/125000)⟩, ⟨359, true, (136253/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨256, true, (76821/500000)⟩, ⟨78, true, (38371/200000)⟩, ⟨17, true, (19371/200000)⟩, ⟨27, true, (4051/25000)⟩, ⟨157, true, (161871/1000000)⟩, ⟨147, true, (40887/250000)⟩, ⟨149, true, (25327/125000)⟩, ⟨359, true, (136253/500000)⟩, ⟨456, true, (112943/1000000)⟩, ⟨235, true, (38183/200000)⟩, ⟨578, true, (91401/250000)⟩, ⟨138, true, (218333/500000)⟩, ⟨136, true, (182313/500000)⟩, ⟨347, true, (374867/1000000)⟩, ⟨129, true, (41143/125000)⟩, ⟨56, true, (91401/250000)⟩, ⟨45, true, (7921/20000)⟩, ⟨236, true, (28633/250000)⟩, ⟨579, true, (33193/250000)⟩, ⟨569, true, (132403/1000000)⟩, ⟨346, true, (103241/1000000)⟩, ⟨357, true, (144373/500000)⟩, ⟨135, false, (690987/1000000)⟩, ⟨123, true, (26001/200000)⟩, ⟨247, true, (189789/500000)⟩, ⟨24, true, (233343/500000)⟩, ⟨234, true, (26001/200000)⟩, ⟨127, true, (27077/250000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 19, 21, 22, 23, 24, 27, 32, 36, 41, 42, 46, 47, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 70, [48, 67, 6, 66, 52, 2, 29], ⟨79, true, (1491/12500)⟩⟩, ⟨.polynomial 30, [26, 56, 61, 70, 69, 10, 34], ⟨26, true, (140369/500000)⟩⟩, ⟨.polynomial 32, [62, 23, 53, 11, 26, 57, 35], ⟨267, true, (48433/250000)⟩⟩, ⟨.polynomial 33, [51, 23, 9, 58, 55, 15, 32], ⟨369, true, (101887/500000)⟩⟩, ⟨.polynomial 37, [74, 22, 13, 3, 73, 63, 45], ⟨379, true, (28477/200000)⟩⟩, ⟨.polynomial 38, [3, 73, 65], ⟨24, true, (233369/500000)⟩⟩, ⟨.polynomial 40, [73, 8, 11], ⟨14, true, (353403/1000000)⟩⟩, ⟨.polynomial 74, [9, 8, 51], ⟨18, true, (38171/100000)⟩⟩]
def state54 : List Endpoint := [⟨18, true, (38171/100000)⟩, ⟨14, true, (353403/1000000)⟩, ⟨24, true, (233369/500000)⟩, ⟨379, true, (28477/200000)⟩, ⟨369, true, (101887/500000)⟩, ⟨267, true, (48433/250000)⟩, ⟨26, true, (140369/500000)⟩, ⟨79, true, (1491/12500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [68, 8, 16], ⟨245, true, (71917/200000)⟩⟩, ⟨.polynomial 43, [69, 6, 60], ⟨247, true, (94933/250000)⟩⟩, ⟨.polynomial 75, [37, 7, 56], ⟨126, true, (2469/6250)⟩⟩, ⟨.polynomial 45, [31, 66, 19], ⟨345, true, (4831/15625)⟩⟩, ⟨.polynomial 78, [34, 43, 23], ⟨158, false, (333397/500000)⟩⟩, ⟨.polynomial 76, [5, 43], ⟨13, true, (20221/125000)⟩⟩, ⟨.polynomial 51, [4, 50], ⟨257, true, (4123/25000)⟩⟩, ⟨.polynomial 55, [3], ⟨135, false, (10794/15625)⟩⟩]
def state55 : List Endpoint := [⟨135, false, (10794/15625)⟩, ⟨257, true, (4123/25000)⟩, ⟨13, true, (20221/125000)⟩, ⟨158, false, (333397/500000)⟩, ⟨345, true, (4831/15625)⟩, ⟨126, true, (2469/6250)⟩, ⟨247, true, (94933/250000)⟩, ⟨245, true, (71917/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [58, 76, 84, 14, 2, 39, 48], ⟨136, false, (127919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [59, 77, 85, 15, 33, 8], ⟨456, true, (56493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [60, 78, 86, 16, 11, 79], ⟨146, true, (156613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [60, 4, 85, 22, 83, 33, 67], ⟨179, true, (127837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [60, 79, 19, 23, 89, 29, 27], ⟨357, true, (288853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [61, 80, 20, 24, 37, 12, 73], ⟨457, true, (105121/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [62, 81, 21, 25, 37, 22, 41], ⟨567, true, (89873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 33, 24, 89, 93, 32, 85], ⟨237, true, (28849/250000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (28849/250000)⟩, ⟨567, true, (89873/500000)⟩, ⟨457, true, (105121/500000)⟩, ⟨357, true, (288853/1000000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨146, true, (156613/1000000)⟩, ⟨456, true, (56493/500000)⟩, ⟨136, false, (127919/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 5, 13, 84, 50, 82], ⟨346, true, (51621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 6, 14, 85, 87, 82, 36], ⟨368, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 31, 53, 16, 88, 83, 37], ⟨378, true, (25169/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [61, 7, 86, 54, 44, 39, 23], ⟨367, true, (44717/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [60, 33, 82, 41, 51, 89], ⟨127, true, (108309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [57, 80, 1, 4, 85, 82, 33], ⟨156, true, (252473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [58, 81, 2, 5, 37, 82, 48], ⟨569, true, (132427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [15, 35, 85, 10, 64, 60], ⟨457, false, (12497/40000)⟩⟩]
def state57 : List Endpoint := [⟨457, false, (12497/40000)⟩, ⟨569, true, (132427/1000000)⟩, ⟨156, true, (252473/1000000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨367, true, (44717/250000)⟩, ⟨378, true, (25169/100000)⟩, ⟨368, true, (16483/125000)⟩, ⟨346, true, (51621/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨457, false, (12497/40000)⟩, ⟨569, true, (132427/1000000)⟩, ⟨156, true, (252473/1000000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨367, true, (44717/250000)⟩, ⟨378, true, (25169/100000)⟩, ⟨368, true, (16483/125000)⟩, ⟨346, true, (51621/500000)⟩, ⟨237, true, (28849/250000)⟩, ⟨567, true, (89873/500000)⟩, ⟨457, true, (105121/500000)⟩, ⟨357, true, (288853/1000000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨146, true, (156613/1000000)⟩, ⟨456, true, (56493/500000)⟩, ⟨136, false, (127919/250000)⟩, ⟨135, false, (10794/15625)⟩, ⟨257, true, (4123/25000)⟩, ⟨158, false, (333397/500000)⟩, ⟨247, true, (94933/250000)⟩, ⟨24, true, (233369/500000)⟩, ⟨379, true, (28477/200000)⟩, ⟨256, true, (76821/500000)⟩, ⟨157, true, (161871/1000000)⟩, ⟨359, true, (136253/500000)⟩, ⟨235, true, (38183/200000)⟩, ⟨123, true, (26001/200000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 26, 27, 32, 36, 39, 41, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [16, 23, 53, 11, 30, 18], ⟨578, false, (129359/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 46, 5, 54, 25, 48, 2], ⟨579, true, (16599/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [1, 44, 48, 11, 27, 10, 63], ⟨236, true, (114623/1000000)⟩⟩, ⟨.polynomial 2, [68, 67, 13], ⟨45, true, (198121/500000)⟩⟩, ⟨.polynomial 57, [68, 66, 13], ⟨56, true, (182873/500000)⟩⟩, ⟨.polynomial 58, [64, 27, 19], ⟨245, true, (89907/250000)⟩⟩, ⟨.polynomial 79, [9, 64, 18], ⟨129, true, (164573/500000)⟩⟩, ⟨.polynomial 60, [14, 61, 21], ⟨345, true, (77307/250000)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (77307/250000)⟩, ⟨129, true, (164573/500000)⟩, ⟨245, true, (89907/250000)⟩, ⟨56, true, (182873/500000)⟩, ⟨45, true, (198121/500000)⟩, ⟨236, true, (114623/1000000)⟩, ⟨579, true, (16599/125000)⟩, ⟨578, false, (129359/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [62, 14, 54], ⟨358, true, (39733/125000)⟩⟩, ⟨.polynomial 62, [62, 13, 54], ⟨136, true, (91217/250000)⟩⟩, ⟨.polynomial 3, [63, 15, 53], ⟨138, true, (43769/100000)⟩⟩, ⟨.polynomial 63, [64, 32, 23], ⟨139, true, (181611/500000)⟩⟩, ⟨.polynomial 64, [25, 61, 56], ⟨148, true, (342613/1000000)⟩⟩, ⟨.polynomial 4, [15, 59, 57], ⟨158, true, (438473/1000000)⟩⟩, ⟨.polynomial 65, [23, 60, 56], ⟨578, true, (182873/500000)⟩⟩, ⟨.polynomial 10, [83, 6, 82, 76, 52], ⟨235, true, (38193/200000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (38193/200000)⟩, ⟨578, true, (182873/500000)⟩, ⟨158, true, (438473/1000000)⟩, ⟨148, true, (342613/1000000)⟩, ⟨139, true, (181611/500000)⟩, ⟨138, true, (43769/100000)⟩, ⟨136, true, (91217/250000)⟩, ⟨358, true, (39733/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 13, [12, 75, 82, 10, 57], ⟨456, true, (113021/1000000)⟩⟩, ⟨.polynomial 20, [9, 64, 72, 68, 45], ⟨359, true, (272543/1000000)⟩⟩, ⟨.polynomial 66, [75, 65, 6, 70, 34], ⟨149, true, (202679/1000000)⟩⟩, ⟨.polynomial 23, [76, 62, 72, 6, 48], ⟨147, true, (163549/1000000)⟩⟩, ⟨.polynomial 24, [75, 63, 73, 6, 49], ⟨157, true, (259/1600)⟩⟩, ⟨.polynomial 67, [86, 38, 85, 40, 21], ⟨27, true, (162127/1000000)⟩⟩, ⟨.polynomial 68, [87, 1, 86, 2, 22], ⟨17, true, (96869/1000000)⟩⟩, ⟨.polynomial 69, [88, 8, 87, 71, 23], ⟨78, true, (95961/500000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (95961/500000)⟩, ⟨17, true, (96869/1000000)⟩, ⟨27, true, (162127/1000000)⟩, ⟨157, true, (259/1600)⟩, ⟨147, true, (163549/1000000)⟩, ⟨149, true, (202679/1000000)⟩, ⟨359, true, (272543/1000000)⟩, ⟨456, true, (113021/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [8, 90, 78, 44, 21, 20, 62], ⟨256, true, (153739/1000000)⟩⟩, ⟨.polynomial 70, [72, 90, 6, 89, 76, 2, 53], ⟨79, true, (119303/1000000)⟩⟩, ⟨.polynomial 30, [46, 80, 85, 93, 92, 10, 58], ⟨26, true, (280761/1000000)⟩⟩, ⟨.polynomial 32, [86, 38, 77, 11, 46, 81, 59], ⟨267, true, (96901/500000)⟩⟩, ⟨.polynomial 33, [75, 35, 9, 82, 79, 18, 56], ⟨369, true, (203867/1000000)⟩⟩, ⟨.polynomial 37, [97, 27, 13, 3, 96, 87, 69], ⟨379, true, (28481/200000)⟩⟩, ⟨.polynomial 38, [3, 96, 89], ⟨24, true, (466761/1000000)⟩⟩, ⟨.polynomial 40, [96, 8, 11], ⟨14, true, (176709/500000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (176709/500000)⟩, ⟨24, true, (466761/1000000)⟩, ⟨379, true, (28481/200000)⟩, ⟨369, true, (203867/1000000)⟩, ⟨267, true, (96901/500000)⟩, ⟨26, true, (280761/1000000)⟩, ⟨79, true, (119303/1000000)⟩, ⟨256, true, (153739/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 74, [9, 8, 75], ⟨18, true, (381791/1000000)⟩⟩, ⟨.polynomial 42, [92, 8, 16], ⟨245, true, (4497/12500)⟩⟩, ⟨.polynomial 43, [93, 6, 84], ⟨247, true, (189901/500000)⟩⟩, ⟨.polynomial 75, [38, 7, 80], ⟨126, true, (395111/1000000)⟩⟩, ⟨.polynomial 45, [43, 90, 19], ⟨345, true, (309263/1000000)⟩⟩, ⟨.polynomial 78, [53, 67, 26], ⟨158, false, (665599/1000000)⟩⟩, ⟨.polynomial 81, [91, 8, 50], ⟨139, true, (181621/500000)⟩⟩, ⟨.polynomial 76, [6, 68], ⟨13, true, (80901/500000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (80901/500000)⟩, ⟨139, true, (181621/500000)⟩, ⟨158, false, (665599/1000000)⟩, ⟨345, true, (309263/1000000)⟩, ⟨126, true, (395111/1000000)⟩, ⟨247, true, (189901/500000)⟩, ⟨245, true, (4497/12500)⟩, ⟨18, true, (381791/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨13, true, (80901/500000)⟩, ⟨139, true, (181621/500000)⟩, ⟨158, false, (665599/1000000)⟩, ⟨345, true, (309263/1000000)⟩, ⟨126, true, (395111/1000000)⟩, ⟨247, true, (189901/500000)⟩, ⟨245, true, (4497/12500)⟩, ⟨14, true, (176709/500000)⟩, ⟨24, true, (466761/1000000)⟩, ⟨369, true, (203867/1000000)⟩, ⟨26, true, (280761/1000000)⟩, ⟨79, true, (119303/1000000)⟩, ⟨256, true, (153739/1000000)⟩, ⟨78, true, (95961/500000)⟩, ⟨27, true, (162127/1000000)⟩, ⟨157, true, (259/1600)⟩, ⟨147, true, (163549/1000000)⟩, ⟨359, true, (272543/1000000)⟩, ⟨235, true, (38193/200000)⟩, ⟨578, true, (182873/500000)⟩, ⟨138, true, (43769/100000)⟩, ⟨136, true, (91217/250000)⟩, ⟨129, true, (164573/500000)⟩, ⟨56, true, (182873/500000)⟩, ⟨45, true, (198121/500000)⟩, ⟨236, true, (114623/1000000)⟩, ⟨579, true, (16599/125000)⟩, ⟨569, true, (132427/1000000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨346, true, (51621/500000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨123, true, (26001/200000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨358, false, (412473/1000000)⟩, ⟨134, false, (396107577727/500000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨58, false, (838779/1000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 29, 30, 33, 35, 36, 37, 38, 41, 43, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [5, 40], ⟨257, true, (3299/20000)⟩⟩, ⟨.polynomial 55, [4], ⟨135, false, (690737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 66, 73, 12, 2, 33, 38], ⟨136, false, (511671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [49, 67, 74, 13, 27, 9], ⟨456, true, (113041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 68, 75, 14, 11, 69], ⟨146, true, (31323/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [49, 68, 16, 19, 77, 23, 22], ⟨357, true, (36113/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 69, 17, 20, 30, 12, 62], ⟨457, true, (21033/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 70, 18, 21, 30, 19, 34], ⟨567, true, (179809/1000000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (179809/1000000)⟩, ⟨457, true, (21033/100000)⟩, ⟨357, true, (36113/125000)⟩, ⟨146, true, (31323/200000)⟩, ⟨456, true, (113041/1000000)⟩, ⟨136, false, (511671/1000000)⟩, ⟨135, false, (690737/1000000)⟩, ⟨257, true, (3299/20000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 27, 21, 77, 81, 26, 74], ⟨237, true, (23083/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 4, 13, 73, 75, 70, 29], ⟨368, true, (6599/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 26, 38, 15, 76, 71, 30], ⟨378, true, (252193/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [49, 41, 74, 39, 36, 32, 20], ⟨367, true, (178987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [44, 67, 0, 41, 72, 69, 27], ⟨156, true, (50497/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [45, 68, 1, 42, 30, 69, 39], ⟨569, true, (132437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [12, 29, 72, 8, 51, 47], ⟨457, false, (156203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [13, 30, 73, 9, 50, 17], ⟨578, false, (64583/125000)⟩⟩]
def state64 : List Endpoint := [⟨578, false, (64583/125000)⟩, ⟨457, false, (156203/500000)⟩, ⟨569, true, (132437/1000000)⟩, ⟨156, true, (50497/200000)⟩, ⟨367, true, (178987/1000000)⟩, ⟨378, true, (252193/1000000)⟩, ⟨368, true, (6599/50000)⟩, ⟨237, true, (23083/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 66, 4, 74, 33, 68, 2], ⟨579, true, (132801/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [1, 64, 68, 9, 35, 8, 83], ⟨236, true, (28667/250000)⟩⟩, ⟨.polynomial 2, [88, 87, 11], ⟨45, true, (39633/100000)⟩⟩, ⟨.polynomial 57, [88, 86, 11], ⟨56, true, (365809/1000000)⟩⟩, ⟨.polynomial 58, [84, 32, 16], ⟨245, true, (17989/50000)⟩⟩, ⟨.polynomial 60, [50, 80, 17], ⟨345, true, (309283/1000000)⟩⟩, ⟨.polynomial 61, [81, 12, 73], ⟨358, true, (15899/50000)⟩⟩, ⟨.polynomial 62, [81, 11, 73], ⟨136, true, (364987/1000000)⟩⟩]
def state65 : List Endpoint := [⟨136, true, (364987/1000000)⟩, ⟨358, true, (15899/50000)⟩, ⟨345, true, (309283/1000000)⟩, ⟨245, true, (17989/50000)⟩, ⟨56, true, (365809/1000000)⟩, ⟨45, true, (39633/100000)⟩, ⟨236, true, (28667/250000)⟩, ⟨579, true, (132801/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨136, true, (364987/1000000)⟩, ⟨358, true, (15899/50000)⟩, ⟨345, true, (309283/1000000)⟩, ⟨245, true, (17989/50000)⟩, ⟨56, true, (365809/1000000)⟩, ⟨45, true, (39633/100000)⟩, ⟨236, true, (28667/250000)⟩, ⟨579, true, (132801/1000000)⟩, ⟨457, false, (156203/500000)⟩, ⟨569, true, (132437/1000000)⟩, ⟨156, true, (50497/200000)⟩, ⟨378, true, (252193/1000000)⟩, ⟨357, true, (36113/125000)⟩, ⟨146, true, (31323/200000)⟩, ⟨135, false, (690737/1000000)⟩, ⟨257, true, (3299/20000)⟩, ⟨139, true, (181621/500000)⟩, ⟨247, true, (189901/500000)⟩, ⟨24, true, (466761/1000000)⟩, ⟨129, true, (164573/500000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨346, true, (51621/500000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨245, false, (578704156203/1000000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨34, false, (43330051153/62500000000)⟩, ⟨29, false, (511603424207/1000000000000)⟩, ⟨25, false, (15760017683/25000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 18, 19, 22, 23, 25, 29, 32, 46, 52, 53, 54, 56, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 3, [46, 11, 36], ⟨138, true, (438193/1000000)⟩⟩, ⟨.polynomial 64, [14, 43, 38], ⟨148, true, (68523/200000)⟩⟩, ⟨.polynomial 4, [12, 41, 39], ⟨158, true, (87697/200000)⟩⟩, ⟨.polynomial 10, [63, 4, 62, 57, 33], ⟨235, true, (190989/1000000)⟩⟩, ⟨.polynomial 13, [9, 56, 62, 7, 38], ⟨456, true, (113057/1000000)⟩⟩, ⟨.polynomial 20, [7, 45, 53, 49, 29], ⟨359, true, (272559/1000000)⟩⟩, ⟨.polynomial 66, [56, 46, 22, 51, 20], ⟨149, true, (50677/250000)⟩⟩, ⟨.polynomial 23, [57, 43, 53, 5, 32], ⟨147, true, (3271/20000)⟩⟩]
def state66 : List Endpoint := [⟨147, true, (3271/20000)⟩, ⟨149, true, (50677/250000)⟩, ⟨359, true, (272559/1000000)⟩, ⟨456, true, (113057/1000000)⟩, ⟨235, true, (190989/1000000)⟩, ⟨158, true, (87697/200000)⟩, ⟨148, true, (68523/200000)⟩, ⟨138, true, (438193/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 24, [56, 44, 54, 5, 33], ⟨157, true, (161877/1000000)⟩⟩, ⟨.polynomial 67, [66, 24, 65, 26, 17], ⟨27, true, (81083/500000)⟩⟩, ⟨.polynomial 68, [67, 1, 66, 2, 18], ⟨17, true, (24219/250000)⟩⟩, ⟨.polynomial 77, [7, 69, 58, 29, 17, 16, 42], ⟨256, true, (76893/500000)⟩⟩, ⟨.polynomial 70, [52, 69, 5, 68, 56, 1, 36], ⟨79, true, (59657/500000)⟩⟩, ⟨.polynomial 30, [31, 60, 65, 72, 71, 9, 39], ⟨26, true, (280771/1000000)⟩⟩, ⟨.polynomial 32, [66, 26, 57, 10, 31, 61, 40], ⟨267, true, (96917/500000)⟩⟩, ⟨.polynomial 33, [55, 36, 8, 62, 59, 15, 39], ⟨369, true, (25489/125000)⟩⟩]
def state67 : List Endpoint := [⟨369, true, (25489/125000)⟩, ⟨267, true, (96917/500000)⟩, ⟨26, true, (280771/1000000)⟩, ⟨79, true, (59657/500000)⟩, ⟨256, true, (76893/500000)⟩, ⟨17, true, (24219/250000)⟩, ⟨27, true, (81083/500000)⟩, ⟨157, true, (161877/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 37, [76, 23, 12, 3, 75, 67, 49], ⟨379, true, (71207/500000)⟩⟩, ⟨.polynomial 38, [3, 75, 69], ⟨24, true, (466771/1000000)⟩⟩, ⟨.polynomial 40, [75, 7, 10], ⟨14, true, (176713/500000)⟩⟩, ⟨.polynomial 42, [71, 7, 14], ⟨245, true, (359843/1000000)⟩⟩, ⟨.polynomial 43, [72, 5, 63], ⟨247, true, (189917/500000)⟩⟩, ⟨.polynomial 75, [41, 6, 59], ⟨126, true, (395143/1000000)⟩⟩, ⟨.polynomial 45, [43, 69, 17], ⟨345, true, (309299/1000000)⟩⟩, ⟨.polynomial 81, [69, 6, 45], ⟨139, true, (363251/1000000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (363251/1000000)⟩, ⟨345, true, (309299/1000000)⟩, ⟨126, true, (395143/1000000)⟩, ⟨247, true, (189917/500000)⟩, ⟨245, true, (359843/1000000)⟩, ⟨14, true, (176713/500000)⟩, ⟨24, true, (466771/1000000)⟩, ⟨379, true, (71207/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 51, [3, 53], ⟨257, true, (41241/250000)⟩⟩, ⟨.polynomial 55, [2], ⟨135, false, (690701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [60, 78, 84, 12, 31, 6], ⟨456, true, (113067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [61, 79, 85, 13, 8, 80], ⟨146, true, (19577/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [60, 79, 15, 18, 87, 24, 22], ⟨357, true, (288927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [61, 80, 16, 19, 34, 9, 73], ⟨457, true, (210371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [62, 81, 17, 20, 34, 18, 39], ⟨567, true, (89919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 3, 9, 83, 85, 80, 30], ⟨368, true, (132037/1000000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (132037/1000000)⟩, ⟨567, true, (89919/500000)⟩, ⟨457, true, (210371/1000000)⟩, ⟨357, true, (288927/1000000)⟩, ⟨146, true, (19577/125000)⟩, ⟨456, true, (113067/1000000)⟩, ⟨135, false, (690701/1000000)⟩, ⟨257, true, (41241/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨368, true, (132037/1000000)⟩, ⟨567, true, (89919/500000)⟩, ⟨457, true, (210371/1000000)⟩, ⟨357, true, (288927/1000000)⟩, ⟨456, true, (113067/1000000)⟩, ⟨135, false, (690701/1000000)⟩, ⟨257, true, (41241/250000)⟩, ⟨139, true, (363251/1000000)⟩, ⟨247, true, (189917/500000)⟩, ⟨24, true, (466771/1000000)⟩, ⟨369, true, (25489/125000)⟩, ⟨256, true, (76893/500000)⟩, ⟨157, true, (161877/1000000)⟩, ⟨147, true, (3271/20000)⟩, ⟨138, true, (438193/1000000)⟩, ⟨136, true, (364987/1000000)⟩, ⟨236, true, (28667/250000)⟩, ⟨129, true, (164573/500000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨346, true, (51621/500000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨347, false, (263781/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨345, false, (412473/1000000)⟩, ⟨129, false, (511755023781/1000000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨38, false, (220462330011/500000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (103892422273/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (587527/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (587527/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 5, 6, 7, 8, 11, 14, 16, 20, 23, 24, 31, 32, 38, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [26, 13, 18, 8, 48, 43, 14], ⟨378, true, (126219/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [26, 21, 46, 19, 17, 16, 11], ⟨367, true, (35809/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [23, 39, 0, 21, 44, 41, 14], ⟨156, true, (252491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [8, 15, 43, 6, 27, 25], ⟨457, false, (312397/1000000)⟩⟩, ⟨.polynomial 2, [55, 54, 6], ⟨45, true, (396371/1000000)⟩⟩, ⟨.polynomial 58, [51, 16, 9], ⟨245, true, (359853/1000000)⟩⟩, ⟨.polynomial 60, [25, 47, 10], ⟨345, true, (309309/1000000)⟩⟩, ⟨.polynomial 61, [48, 7, 40], ⟨358, true, (318037/1000000)⟩⟩]
def state70 : List Endpoint := [⟨358, true, (318037/1000000)⟩, ⟨345, true, (309309/1000000)⟩, ⟨245, true, (359853/1000000)⟩, ⟨45, true, (396371/1000000)⟩, ⟨457, false, (312397/1000000)⟩, ⟨156, true, (252491/1000000)⟩, ⟨367, true, (35809/200000)⟩, ⟨378, true, (126219/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 3, [48, 7, 38], ⟨138, true, (219219/500000)⟩⟩, ⟨.polynomial 4, [6, 42, 40], ⟨158, true, (438491/1000000)⟩⟩, ⟨.polynomial 65, [11, 43, 39], ⟨578, true, (182919/500000)⟩⟩, ⟨.polynomial 10, [65, 3, 64, 59, 38], ⟨235, true, (191001/1000000)⟩⟩, ⟨.polynomial 13, [7, 58, 64, 6, 40], ⟨456, true, (56537/500000)⟩⟩, ⟨.polynomial 20, [6, 47, 55, 51, 35], ⟨359, true, (272567/1000000)⟩⟩, ⟨.polynomial 66, [58, 48, 21, 53, 19], ⟨149, true, (202721/1000000)⟩⟩, ⟨.polynomial 24, [57, 45, 55, 5, 38], ⟨157, true, (80939/500000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (80939/500000)⟩, ⟨149, true, (202721/1000000)⟩, ⟨359, true, (272567/1000000)⟩, ⟨456, true, (56537/500000)⟩, ⟨235, true, (191001/1000000)⟩, ⟨578, true, (182919/500000)⟩, ⟨158, true, (438491/1000000)⟩, ⟨138, true, (219219/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 67, [67, 22, 66, 24, 12], ⟨27, true, (32437/200000)⟩⟩, ⟨.polynomial 68, [68, 1, 67, 30, 13], ⟨17, true, (96879/1000000)⟩⟩, ⟨.polynomial 69, [69, 7, 68, 53, 14], ⟨78, true, (191967/1000000)⟩⟩, ⟨.polynomial 70, [53, 70, 4, 69, 57, 1, 41], ⟨79, true, (119319/1000000)⟩⟩, ⟨.polynomial 30, [29, 61, 66, 73, 72, 8, 44], ⟨26, true, (35097/125000)⟩⟩, ⟨.polynomial 32, [67, 24, 58, 9, 29, 62, 45], ⟨267, true, (193849/1000000)⟩⟩, ⟨.polynomial 73, [17, 51, 72, 58, 73, 55, 18], ⟨68, true, (17337/100000)⟩⟩, ⟨.polynomial 82, [6, 3, 68], ⟨29, true, (46813/125000)⟩⟩]
def state72 : List Endpoint := [⟨29, true, (46813/125000)⟩, ⟨68, true, (17337/100000)⟩, ⟨267, true, (193849/1000000)⟩, ⟨26, true, (35097/125000)⟩, ⟨79, true, (119319/1000000)⟩, ⟨78, true, (191967/1000000)⟩, ⟨17, true, (96879/1000000)⟩, ⟨27, true, (32437/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨29, true, (46813/125000)⟩, ⟨68, true, (17337/100000)⟩, ⟨267, true, (193849/1000000)⟩, ⟨26, true, (35097/125000)⟩, ⟨78, true, (191967/1000000)⟩, ⟨17, true, (96879/1000000)⟩, ⟨27, true, (32437/200000)⟩, ⟨359, true, (272567/1000000)⟩, ⟨456, true, (56537/500000)⟩, ⟨138, true, (219219/500000)⟩, ⟨358, true, (318037/1000000)⟩, ⟨147, true, (3271/20000)⟩, ⟨129, true, (164573/500000)⟩, ⟨127, true, (108309/1000000)⟩, ⟨346, true, (51621/500000)⟩, ⟨138, false, (147363428121/250000000000)⟩, ⟨124, false, (102794946529/125000000000)⟩, ⟨24, false, (38873014393/62500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 6, 7, 10, 11, 15, 16, 37, 41, 42, 43, 47, 50, 52, 54, 56, 58, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 40, [32, 5, 11], ⟨14, true, (353429/1000000)⟩⟩, ⟨.polynomial 83, [34, 2, 22], ⟨48, true, (35937/100000)⟩⟩, ⟨.polynomial 74, [7, 6, 20], ⟨18, true, (190923/500000)⟩⟩, ⟨.polynomial 43, [31, 5, 25], ⟨247, true, (379849/1000000)⟩⟩, ⟨.polynomial 45, [18, 28, 12], ⟨345, true, (77329/250000)⟩⟩, ⟨.polynomial 55, [0], ⟨135, false, (172671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [23, 34, 39, 9, 5, 35], ⟨146, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [23, 18, 20, 3, 37, 32, 16], ⟨378, true, (126279/500000)⟩⟩]
def state73 : List Endpoint := [⟨378, true, (126279/500000)⟩, ⟨146, true, (156617/1000000)⟩, ⟨135, false, (172671/250000)⟩, ⟨345, true, (77329/250000)⟩, ⟨247, true, (379849/1000000)⟩, ⟨18, true, (190923/500000)⟩, ⟨48, true, (35937/100000)⟩, ⟨14, true, (353429/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 3,5, true⟩, [23, 26, 0, 31, 2, 18], ⟨357, false, (105641/250000)⟩⟩]
def state74 : List Endpoint := [⟨357, false, (105641/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-46813/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-35937/100000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-190923/500000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-164573/500000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-318037/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-272567/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((172671/250000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-32437/200000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-96879/1000000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-156617/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-3271/20000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-191967/1000000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((105641/250000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(2,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[1, 9]), (-1,[1, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (46813/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((46813/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (35937/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((35937/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (190923/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((190923/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (164573/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((164573/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (318037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((318037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (272567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((272567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (172671/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((172671/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (32437/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((32437/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (96879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((96879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (156617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((156617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (3271/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((3271/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (191967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((191967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (105641/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((105641/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation28.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((13499/62500),(433513/1000000)), ((74187/250000),(238991/500000)), ((38437/62500),(145467/200000)), ((38437/62500),(145467/200000)), ((38437/62500),(145467/200000)), ((652897/1000000),(80727/100000)), ((174671/250000),(102899/125000)), ((210489/500000),(73809/125000)), ((50293/200000),(48199/125000)), ((198437/500000),(621281/1000000)), ((923721/1000000),1), ((13499/62500),(93241/250000)), ((244797/1000000),(114851/250000)), ((178949/200000),1)]

def box0 : Box := [((161221/1000000),(90863/200000)), ((249729/1000000),(511403/1000000)), ((587527/1000000),(149089/200000)), ((587527/1000000),(761363/1000000)), ((587527/1000000),(761363/1000000)), ((155873/250000),(836161/1000000)), ((67259/100000),(212053/250000)), ((371277/1000000),(633411/1000000)), ((5431/40000),(422703/1000000)), ((333333/1000000),(675641/1000000)), ((226391/250000),1), ((18177/100000),(401993/1000000)), ((109543/500000),(31989/62500)), ((103677/125000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(249729/1000000)⟩, ⟨1,11,false,(401993/1000000)⟩, ⟨2,0,false,(90863/200000)⟩, ⟨3,11,true,(18177/100000)⟩, ⟨4,5,true,(155873/250000)⟩, ⟨5,12,true,(109543/500000)⟩, ⟨6,2,false,(149089/200000)⟩, ⟨6,10,true,(226391/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((161221/1000000),(90863/200000)), ((249729/1000000),(511403/1000000)), ((587527/1000000),(149089/200000)), ((118839/200000),(761363/1000000)), ((587527/1000000),(376489/500000)), ((155873/250000),(51613/62500)), ((67259/100000),(839543/1000000)), ((371277/1000000),(633411/1000000)), ((145773/1000000),(422703/1000000)), ((83691/250000),(675641/1000000)), ((226391/250000),1), ((18177/100000),(401993/1000000)), ((109543/500000),(122199/250000)), ((17131/20000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(118839/200000)⟩, ⟨8,12,false,(122199/250000)⟩, ⟨9,4,false,(376489/500000)⟩, ⟨10,5,false,(51613/62500)⟩, ⟨10,13,true,(17131/20000)⟩, ⟨11,6,false,(839543/1000000)⟩, ⟨12,9,true,(83691/250000)⟩, ⟨13,8,true,(145773/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((161221/1000000),(90863/200000)), ((249729/1000000),(511403/1000000)), ((587527/1000000),(149089/200000)), ((118839/200000),(761363/1000000)), ((587527/1000000),(376489/500000)), ((155873/250000),(51613/62500)), ((680527/1000000),(839543/1000000)), ((96591/250000),(123819/200000)), ((164963/1000000),(410351/1000000)), ((356183/1000000),(10201/15625)), ((226391/250000),1), ((18177/100000),(401993/1000000)), ((109543/500000),(122199/250000)), ((17131/20000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(312923/500000)⟩, ⟨15,9,false,(10201/15625)⟩, ⟨16,9,true,(356183/1000000)⟩, ⟨17,7,false,(123819/200000)⟩, ⟨18,7,true,(96591/250000)⟩, ⟨19,8,false,(410351/1000000)⟩, ⟨20,6,true,(680527/1000000)⟩, ⟨21,8,true,(164963/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((187607/1000000),(90863/200000)), ((249729/1000000),(50097/100000)), ((587527/1000000),(149089/200000)), ((118839/200000),(149089/200000)), ((118839/200000),(149089/200000)), ((155873/250000),(164663/200000)), ((680527/1000000),(839543/1000000)), ((96591/250000),(123819/200000)), ((88769/500000),(410351/1000000)), ((356183/1000000),(10201/15625)), ((226391/250000),1), ((187607/1000000),(401993/1000000)), ((109543/500000),(122199/250000)), ((17131/20000),1)]
def cutGroup3 : List Cut := [⟨22,4,false,(149089/200000)⟩, ⟨23,0,true,(187607/1000000)⟩, ⟨24,11,true,(187607/1000000)⟩, ⟨25,5,false,(164663/200000)⟩, ⟨26,3,false,(149089/200000)⟩, ⟨26,4,true,(118839/200000)⟩, ⟨27,1,false,(50097/100000)⟩, ⟨28,8,true,(88769/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((187607/1000000),(441469/1000000)), ((279349/1000000),(50097/100000)), ((118839/200000),(368579/500000)), ((118839/200000),(149089/200000)), ((118839/200000),(149089/200000)), ((128471/200000),(164663/200000)), ((680527/1000000),(839543/1000000)), ((96591/250000),(123819/200000)), ((88769/500000),(410351/1000000)), ((356183/1000000),(10201/15625)), ((226391/250000),1), ((199529/1000000),(15443/40000)), ((233479/1000000),(122199/250000)), ((17131/20000),1)]
def cutGroup4 : List Cut := [⟨29,2,true,(118839/200000)⟩, ⟨0,1,true,(279349/1000000)⟩, ⟨1,11,false,(15443/40000)⟩, ⟨2,0,false,(441469/1000000)⟩, ⟨3,11,true,(199529/1000000)⟩, ⟨4,5,true,(128471/200000)⟩, ⟨5,12,true,(233479/1000000)⟩, ⟨6,2,false,(368579/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((187607/1000000),(441469/1000000)), ((279349/1000000),(50097/100000)), ((118839/200000),(368579/500000)), ((151421/250000),(149089/200000)), ((118839/200000),(744407/1000000)), ((128471/200000),(817979/1000000)), ((680527/1000000),(165929/200000)), ((96591/250000),(123819/200000)), ((88769/500000),(410351/1000000)), ((357677/1000000),(10201/15625)), ((114029/125000),1), ((199529/1000000),(15443/40000)), ((233479/1000000),(236439/500000)), ((879459/1000000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(114029/125000)⟩, ⟨7,3,true,(151421/250000)⟩, ⟨8,12,false,(236439/500000)⟩, ⟨9,4,false,(744407/1000000)⟩, ⟨10,5,false,(817979/1000000)⟩, ⟨10,13,true,(879459/1000000)⟩, ⟨11,6,false,(165929/200000)⟩, ⟨12,9,true,(357677/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((187607/1000000),(441469/1000000)), ((279349/1000000),(50097/100000)), ((118839/200000),(368579/500000)), ((151421/250000),(149089/200000)), ((118839/200000),(744407/1000000)), ((128471/200000),(817979/1000000)), ((137439/200000),(165929/200000)), ((404293/1000000),(300331/500000)), ((88769/500000),(6207/15625)), ((38169/100000),(40097/62500)), ((114029/125000),1), ((199529/1000000),(15443/40000)), ((233479/1000000),(236439/500000)), ((879459/1000000),1)]
def cutGroup6 : List Cut := [⟨30,7,false,(306597/500000)⟩, ⟨14,7,false,(612001/1000000)⟩, ⟨15,9,false,(40097/62500)⟩, ⟨16,9,true,(38169/100000)⟩, ⟨17,7,false,(300331/500000)⟩, ⟨18,7,true,(404293/1000000)⟩, ⟨19,8,false,(6207/15625)⟩, ⟨20,6,true,(137439/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((203141/1000000),(441469/1000000)), ((279349/1000000),(1548/3125)), ((118839/200000),(368579/500000)), ((151421/250000),(368579/500000)), ((151421/250000),(368579/500000)), ((128471/200000),(815359/1000000)), ((137439/200000),(165929/200000)), ((404293/1000000),(300331/500000)), ((88769/500000),(6207/15625)), ((38169/100000),(40097/62500)), ((114029/125000),1), ((203141/1000000),(15443/40000)), ((233479/1000000),(236439/500000)), ((879459/1000000),1)]
def cutGroup7 : List Cut := [⟨22,4,false,(368579/500000)⟩, ⟨23,0,true,(203141/1000000)⟩, ⟨24,1,false,(496273/1000000)⟩, ⟨24,11,true,(203141/1000000)⟩, ⟨25,5,false,(815359/1000000)⟩, ⟨26,3,false,(368579/500000)⟩, ⟨26,4,true,(151421/250000)⟩, ⟨27,1,false,(1548/3125)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((203141/1000000),(433513/1000000)), ((74187/250000),(97561/200000)), ((151421/250000),(368579/500000)), ((151421/250000),(368579/500000)), ((151421/250000),(368579/500000)), ((128471/200000),(815359/1000000)), ((137439/200000),(165929/200000)), ((404293/1000000),(300331/500000)), ((110063/500000),(6207/15625)), ((38169/100000),(40097/62500)), ((114029/125000),1), ((105583/500000),(93241/250000)), ((233479/1000000),(236439/500000)), ((879459/1000000),1)]
def cutGroup8 : List Cut := [⟨28,8,true,(110063/500000)⟩, ⟨29,2,true,(151421/250000)⟩, ⟨0,1,true,(74187/250000)⟩, ⟨1,11,false,(94447/250000)⟩, ⟨31,11,false,(93241/250000)⟩, ⟨2,0,false,(433513/1000000)⟩, ⟨3,1,false,(97561/200000)⟩, ⟨3,11,true,(105583/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((203141/1000000),(433513/1000000)), ((74187/250000),(97561/200000)), ((151421/250000),(145467/200000)), ((38437/62500),(368579/500000)), ((151421/250000),(735873/1000000)), ((652897/1000000),(40531/50000)), ((137439/200000),(165929/200000)), ((404293/1000000),(300331/500000)), ((110063/500000),(6207/15625)), ((38169/100000),(40097/62500)), ((923721/1000000),1), ((105583/500000),(93241/250000)), ((244797/1000000),(464591/1000000)), ((879459/1000000),1)]
def cutGroup9 : List Cut := [⟨4,5,true,(652897/1000000)⟩, ⟨5,12,true,(244797/1000000)⟩, ⟨6,2,false,(145467/200000)⟩, ⟨6,10,true,(923721/1000000)⟩, ⟨7,3,true,(38437/62500)⟩, ⟨8,12,false,(464591/1000000)⟩, ⟨9,4,false,(735873/1000000)⟩, ⟨10,5,false,(40531/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((203141/1000000),(433513/1000000)), ((74187/250000),(97561/200000)), ((151421/250000),(145467/200000)), ((38437/62500),(368579/500000)), ((151421/250000),(735873/1000000)), ((652897/1000000),(40531/50000)), ((137439/200000),(102899/125000)), ((210489/500000),(73809/125000)), ((110063/500000),(6207/15625)), ((198437/500000),(6309/10000)), ((923721/1000000),1), ((105583/500000),(93241/250000)), ((244797/1000000),(464591/1000000)), ((178949/200000),1)]
def cutGroup10 : List Cut := [⟨10,13,true,(178949/200000)⟩, ⟨11,6,false,(102899/125000)⟩, ⟨30,7,false,(596233/1000000)⟩, ⟨32,9,false,(640317/1000000)⟩, ⟨15,9,false,(6309/10000)⟩, ⟨16,9,true,(198437/500000)⟩, ⟨17,7,false,(73809/125000)⟩, ⟨18,7,true,(210489/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((13499/62500),(433513/1000000)), ((74187/250000),(238991/500000)), ((151421/250000),(145467/200000)), ((38437/62500),(368579/500000)), ((151421/250000),(145467/200000)), ((652897/1000000),(80727/100000)), ((174671/250000),(102899/125000)), ((210489/500000),(73809/125000)), ((110063/500000),(48199/125000)), ((198437/500000),(621281/1000000)), ((923721/1000000),1), ((13499/62500),(93241/250000)), ((244797/1000000),(464591/1000000)), ((178949/200000),1)]
def cutGroup11 : List Cut := [⟨19,8,false,(48199/125000)⟩, ⟨20,6,true,(174671/250000)⟩, ⟨33,9,false,(621281/1000000)⟩, ⟨22,4,false,(145467/200000)⟩, ⟨23,0,true,(13499/62500)⟩, ⟨24,1,false,(238991/500000)⟩, ⟨24,11,true,(13499/62500)⟩, ⟨25,5,false,(80727/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,12,false,(114851/250000)⟩, ⟨26,3,false,(145467/200000)⟩, ⟨26,4,true,(38437/62500)⟩, ⟨28,8,true,(50293/200000)⟩, ⟨29,2,true,(38437/62500)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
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
  exact coordinate_bounds p hbox hs hstate74


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8655444847/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2059112987/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-62536956563/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((15510428123/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-53620770877/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-4682346157/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-34531558009/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3419124839/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-29447705151/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-102646470137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-98428490823/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1147/5000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-42071028259/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((4948123359/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7839747793/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-20023801433/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-260763596551/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-90095117741/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((103489672373/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (1,8,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨145, false, (14986905327/40000000000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨129, false, (232926239767/500000000000)⟩, ⟨125, false, (67927719631/100000000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (33498300367/125000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (19644477123/100000000000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨378, true, (37937879369/250000000000)⟩, ⟨367, true, (126065962723/1000000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (402835292307/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (102646470137/500000000000)⟩, ⟨267, true, (1672782089/15625000000)⟩, ⟨129, true, (279/1000)⟩, ⟨125, true, (126132138217/250000000000)⟩, ⟨249, true, (239249158393/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (68130967149/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (1054057851/7812500000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (12469309779/62500000000)⟩, ⟨36, true, (8655444847/31250000000)⟩, ⟨35, true, (38437/62500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (26467015571/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5710681439/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (14986905327/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((14986905327/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (16880477639/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16880477639/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (24063/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24063/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (9476382681/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((9476382681/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (24063/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((24063/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (232926239767/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((232926239767/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (67927719631/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((67927719631/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (39177472431/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((39177472431/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7930226343/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7930226343/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (49001/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((49001/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1052010297/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1052010297/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41841636931/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41841636931/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (24767240587/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((24767240587/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (145467/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((145467/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (64722002437/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((64722002437/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (14811545289/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((14811545289/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (103886301337/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((103886301337/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (586079767089/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((586079767089/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (143488656801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((143488656801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (33498300367/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-33498300367/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (19644477123/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-19644477123/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (3023617319/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-3023617319/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,7,8) false (37937879369/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-37937879369/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,7) true (126065962723/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 7 false
              [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7])] ((-126065962723/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (38437/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-38437/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (402835292307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-402835292307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,9) true (102646470137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
              [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-102646470137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,6,7) true (1672782089/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 7 false
              [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7])] ((-1672782089/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (126132138217/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-126132138217/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (239249158393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-239249158393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (68130967149/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-68130967149/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (1054057851/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-1054057851/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (12469309779/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-12469309779/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (8655444847/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8655444847/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (38437/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-38437/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (26467015571/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-26467015571/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5710681439/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5710681439/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(-1,[24, 57]), (-1,[25, 47]), (1,[27, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(-1,[35, 568]), (1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(-1,[137, 289]), (-1,[178, 239]), (1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 9 3 4 1 7
def clause : Clause := [[(1,[134, 579]), (-1,[147, 359]), (-1,[137, 459]), (-1,[347, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 2 3 4
def clause : Clause := [[(-1,[23, 147]), (-1,[234, 17]), (1,[34, 127]), (-1,[24, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,6,7⟩
def clause : Clause := [[(1,[345, 367]), (-1,[346, 357]), (-1,[347, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(-1,[26, 356]), (1,[36, 256]), (-1,[56, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(-1,[137, 248]), (-1,[178, 234]), (1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(-1,[23, 167]), (-1,[236, 17]), (1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (1,[457, 68]), (-1,[57, 468]), (-1,[47, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(1,[135, 367]), (-1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (-1,[137, 478]), (1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (-1,[137, 578]), (1,[378, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,5,7,9⟩
def clause : Clause := [[(-1,[25, 279]), (-1,[27, 259]), (1,[29, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (1,[17, 378]), (-1,[78, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [[(-1,[235, 467]), (-1,[356, 247]), (1,[256, 347]), (-1,[236, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (-1,[348, 267]), (1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 4 5 0 2 7 9
def clause : Clause := [[(-1,[27, 459]), (-1,[279, 45]), (-1,[79, 245]), (1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 65, 52], ⟨24, true, (49717/125000)⟩⟩, ⟨.polynomial 0, [19, 66, 53], ⟨26, false, (77591/200000)⟩⟩, ⟨.polynomial 1, [70, 67, 44], ⟨34, true, (231487/500000)⟩⟩, ⟨.polynomial 2, [67, 65, 36], ⟨45, true, (95611/250000)⟩⟩, ⟨.polynomial 3, [56, 52, 33], ⟨247, true, (146529/500000)⟩⟩, ⟨.polynomial 4, [47, 41, 34], ⟨347, true, (62413/200000)⟩⟩, ⟨.polynomial 5, [43, 41, 27], ⟨138, true, (337751/1000000)⟩⟩, ⟨.polynomial 6, [33, 31, 29], ⟨158, true, (226993/500000)⟩⟩]
def state0 : List Endpoint := [⟨158, true, (226993/500000)⟩, ⟨138, true, (337751/1000000)⟩, ⟨347, true, (62413/200000)⟩, ⟨247, true, (146529/500000)⟩, ⟨45, true, (95611/250000)⟩, ⟨34, true, (231487/500000)⟩, ⟨26, false, (77591/200000)⟩, ⟨24, true, (49717/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [7, 70, 81, 72, 18], ⟨27, true, (131777/1000000)⟩⟩, ⟨.polynomial 8, [6, 71, 78, 73, 19], ⟨37, true, (93061/500000)⟩⟩, ⟨.polynomial 9, [84, 63, 82, 67, 28], ⟨123, true, (797/6250)⟩⟩, ⟨.polynomial 10, [85, 56, 81, 66, 27], ⟨239, true, (38149/250000)⟩⟩, ⟨.polynomial 11, [86, 50, 81, 67, 24], ⟨235, true, (104903/500000)⟩⟩, ⟨.polynomial 12, [2, 54, 68, 56, 14], ⟨234, true, (70719/500000)⟩⟩, ⟨.polynomial 13, [10, 66, 79, 68, 32], ⟨456, true, (58583/500000)⟩⟩, ⟨.polynomial 14, [81, 67, 80, 68, 33], ⟨146, true, (78829/500000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (78829/500000)⟩, ⟨456, true, (58583/500000)⟩, ⟨234, true, (70719/500000)⟩, ⟨235, true, (104903/500000)⟩, ⟨239, true, (38149/250000)⟩, ⟨123, true, (797/6250)⟩, ⟨37, true, (93061/500000)⟩, ⟨27, true, (131777/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [2, 0, 68, 59, 23], ⟨346, true, (11083/100000)⟩⟩, ⟨.polynomial 16, [86, 41, 78, 56, 19], ⟨56, true, (316191/1000000)⟩⟩, ⟨.polynomial 17, [14, 43, 81, 49, 18], ⟨59, true, (64209/500000)⟩⟩, ⟨.polynomial 18, [73, 44, 69, 50, 19], ⟨259, true, (52447/250000)⟩⟩, ⟨.polynomial 19, [64, 45, 60, 51, 20], ⟨359, true, (221903/1000000)⟩⟩, ⟨.polynomial 20, [74, 46, 70, 55, 27], ⟨149, true, (194367/1000000)⟩⟩, ⟨.polynomial 21, [65, 43, 59, 52, 23], ⟨147, true, (167517/1000000)⟩⟩, ⟨.polynomial 22, [63, 44, 60, 15, 24], ⟨157, true, (92021/500000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (92021/500000)⟩, ⟨147, true, (167517/1000000)⟩, ⟨149, true, (194367/1000000)⟩, ⟨359, true, (221903/1000000)⟩, ⟨259, true, (52447/250000)⟩, ⟨59, true, (64209/500000)⟩, ⟨56, true, (316191/1000000)⟩, ⟨346, true, (11083/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [49, 88, 2, 86, 55, 84, 24], ⟨79, true, (94413/1000000)⟩⟩, ⟨.polynomial 24, [94, 71, 87, 13, 15, 5, 40], ⟨357, true, (232993/1000000)⟩⟩, ⟨.polynomial 25, [22, 72, 88, 77, 90, 6, 41], ⟨457, true, (210093/1000000)⟩⟩, ⟨.polynomial 26, [9, 73, 85, 7, 89, 74, 42], ⟨567, true, (71743/500000)⟩⟩, ⟨.polynomial 27, [65, 73, 49, 16, 21, 74, 33], ⟨378, true, (178309/1000000)⟩⟩, ⟨.polynomial 28, [28, 68, 81, 98, 94, 16, 33], ⟨26, true, (295307/1000000)⟩⟩, ⟨.polynomial 28, [29, 69, 82, 99, 95, 17, 28], ⟨345, true, (36633/125000)⟩⟩, ⟨.polynomial 29, [84, 70, 15, 18, 83, 71, 35], ⟨126, true, (80421/200000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (80421/200000)⟩, ⟨345, true, (36633/125000)⟩, ⟨26, true, (295307/1000000)⟩, ⟨378, true, (178309/1000000)⟩, ⟨567, true, (71743/500000)⟩, ⟨457, true, (210093/1000000)⟩, ⟨357, true, (232993/1000000)⟩, ⟨79, true, (94413/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (80421/200000)⟩, ⟨345, true, (36633/125000)⟩, ⟨26, true, (295307/1000000)⟩, ⟨378, true, (178309/1000000)⟩, ⟨567, true, (71743/500000)⟩, ⟨457, true, (210093/1000000)⟩, ⟨357, true, (232993/1000000)⟩, ⟨79, true, (94413/1000000)⟩, ⟨157, true, (92021/500000)⟩, ⟨147, true, (167517/1000000)⟩, ⟨359, true, (221903/1000000)⟩, ⟨259, true, (52447/250000)⟩, ⟨59, true, (64209/500000)⟩, ⟨346, true, (11083/100000)⟩, ⟨146, true, (78829/500000)⟩, ⟨456, true, (58583/500000)⟩, ⟨234, true, (70719/500000)⟩, ⟨235, true, (104903/500000)⟩, ⟨27, true, (131777/1000000)⟩, ⟨138, true, (337751/1000000)⟩, ⟨347, true, (62413/200000)⟩, ⟨247, true, (146529/500000)⟩, ⟨26, false, (77591/200000)⟩, ⟨24, true, (49717/125000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨129, false, (232926239767/500000000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (126132138217/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (12469309779/62500000000)⟩, ⟨35, true, (38437/62500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 23, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 66, 69, 70, 71, 72, 73, 75, 78, 82, 84, 85, 87, 88, 90, 91, 92, 94, 96, 97, 99, 101, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [62, 6, 50, 17, 21, 56, 27], ⟨267, true, (44437/250000)⟩⟩, ⟨.polynomial 31, [15, 65, 1, 59, 63, 20, 30], ⟨368, true, (53263/500000)⟩⟩, ⟨.polynomial 32, [19, 16, 58, 65, 67, 55, 28], ⟨256, true, (3961/25000)⟩⟩, ⟨.polynomial 33, [12, 13, 57, 54, 23, 50, 29], ⟨579, true, (98723/1000000)⟩⟩, ⟨.polynomial 34, [78, 13, 20, 72, 27, 58, 40], ⟨127, true, (20309/200000)⟩⟩, ⟨.polynomial 35, [78, 46, 60, 71, 77, 9, 36], ⟨367, true, (71279/500000)⟩⟩, ⟨.polynomial 36, [7, 51, 59, 0, 63, 56, 32], ⟨567, true, (1961/12500)⟩⟩, ⟨.polynomial 37, [81, 3, 24, 14, 80, 67, 46], ⟨379, true, (147051/1000000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (147051/1000000)⟩, ⟨567, true, (1961/12500)⟩, ⟨367, true, (71279/500000)⟩, ⟨127, true, (20309/200000)⟩, ⟨579, true, (98723/1000000)⟩, ⟨256, true, (3961/25000)⟩, ⟨368, true, (53263/500000)⟩, ⟨267, true, (44437/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [10, 79, 70], ⟨24, true, (481307/1000000)⟩⟩, ⟨.polynomial 39, [79, 78, 14], ⟨45, true, (396093/1000000)⟩⟩, ⟨.polynomial 40, [80, 78, 19], ⟨14, true, (353517/1000000)⟩⟩, ⟨.polynomial 41, [80, 77, 4], ⟨56, true, (2143/6250)⟩⟩, ⟨.polynomial 42, [74, 9, 27], ⟨245, true, (184303/500000)⟩⟩, ⟨.polynomial 43, [75, 12, 63], ⟨247, true, (90937/250000)⟩⟩, ⟨.polynomial 44, [9, 74, 56], ⟨129, true, (57509/200000)⟩⟩, ⟨.polynomial 45, [28, 71, 30], ⟨345, true, (80249/250000)⟩⟩]
def state5 : List Endpoint := [⟨345, true, (80249/250000)⟩, ⟨129, true, (57509/200000)⟩, ⟨247, true, (90937/250000)⟩, ⟨245, true, (184303/500000)⟩, ⟨56, true, (2143/6250)⟩, ⟨14, true, (353517/1000000)⟩, ⟨45, true, (396093/1000000)⟩, ⟨24, true, (481307/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [72, 14, 62], ⟨358, true, (146263/500000)⟩⟩, ⟨.polynomial 47, [71, 20, 60], ⟨138, true, (364309/1000000)⟩⟩, ⟨.polynomial 48, [32, 67, 62], ⟨148, true, (171829/500000)⟩⟩, ⟨.polynomial 49, [8, 51], ⟨15, true, (167383/1000000)⟩⟩, ⟨.polynomial 50, [6, 50], ⟨257, true, (45821/250000)⟩⟩, ⟨.polynomial 51, [37], ⟨123, true, (70719/500000)⟩⟩, ⟨.polynomial 52, [81], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 53, [7], ⟨135, false, (169751/250000)⟩⟩]
def state6 : List Endpoint := [⟨135, false, (169751/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (70719/500000)⟩, ⟨257, true, (45821/250000)⟩, ⟨15, true, (167383/1000000)⟩, ⟨148, true, (171829/500000)⟩, ⟨138, true, (364309/1000000)⟩, ⟨358, true, (146263/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [64, 86, 95, 26, 98, 60], ⟨36, false, (52801/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [65, 87, 96, 27, 15, 12], ⟨456, true, (123907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 88, 97, 28, 15, 89], ⟨146, true, (169733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 89, 98, 29, 39, 38, 78], ⟨569, true, (58831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [67, 7, 97, 46, 95, 13, 75], ⟨179, true, (12387/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [66, 89, 36, 47, 17, 26, 1], ⟨567, true, (21247/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [62, 35, 99, 100, 104, 46, 47], ⟨237, true, (121531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [63, 36, 100, 101, 71, 61], ⟨247, false, (115847/250000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (115847/250000)⟩, ⟨237, true, (121531/1000000)⟩, ⟨567, true, (21247/125000)⟩, ⟨179, true, (12387/100000)⟩, ⟨569, true, (58831/500000)⟩, ⟨146, true, (169733/1000000)⟩, ⟨456, true, (123907/1000000)⟩, ⟨36, false, (52801/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [64, 37, 101, 102, 68, 59], ⟨347, false, (245099/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [65, 38, 102, 103, 64, 85], ⟨578, false, (248611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 8, 31, 96, 98, 92, 17], ⟨368, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 8, 35, 97, 51, 94], ⟨346, true, (113009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 45, 31, 22, 52, 95], ⟨347, true, (176207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 46, 32, 23, 101, 95, 19], ⟨378, true, (4379/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [6, 88, 37, 100, 101, 47], ⟨146, true, (86451/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [67, 10, 99, 34, 56, 96, 49], ⟨357, true, (293331/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (293331/1000000)⟩, ⟨146, true, (86451/500000)⟩, ⟨378, true, (4379/20000)⟩, ⟨347, true, (176207/500000)⟩, ⟨346, true, (113009/1000000)⟩, ⟨368, true, (3239/25000)⟩, ⟨578, false, (248611/500000)⟩, ⟨347, false, (245099/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨357, true, (293331/1000000)⟩, ⟨146, true, (86451/500000)⟩, ⟨378, true, (4379/20000)⟩, ⟨347, true, (176207/500000)⟩, ⟨346, true, (113009/1000000)⟩, ⟨368, true, (3239/25000)⟩, ⟨578, false, (248611/500000)⟩, ⟨347, false, (245099/500000)⟩, ⟨237, true, (121531/1000000)⟩, ⟨567, true, (21247/125000)⟩, ⟨179, true, (12387/100000)⟩, ⟨456, true, (123907/1000000)⟩, ⟨36, false, (52801/125000)⟩, ⟨135, false, (169751/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (70719/500000)⟩, ⟨257, true, (45821/250000)⟩, ⟨15, true, (167383/1000000)⟩, ⟨148, true, (171829/500000)⟩, ⟨247, true, (90937/250000)⟩, ⟨45, true, (396093/1000000)⟩, ⟨24, true, (481307/1000000)⟩, ⟨379, true, (147051/1000000)⟩, ⟨256, true, (3961/25000)⟩, ⟨26, true, (295307/1000000)⟩, ⟨157, true, (92021/500000)⟩, ⟨147, true, (167517/1000000)⟩, ⟨235, true, (104903/500000)⟩, ⟨26, false, (77591/200000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨129, false, (232926239767/500000000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (126132138217/250000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (38437/62500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 26, 30, 31, 32, 37, 42, 48, 49, 57, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 11, 58, 4, 8, 19, 16], ⟨267, true, (39633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,7, true⟩, [33, 12, 59, 5, 4, 1], ⟨367, true, (85613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 28, 59, 5, 17, 67], ⟨127, true, (29097/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 57, 1, 7, 62, 59, 28], ⟨156, true, (286007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [17, 29, 61, 4, 36, 18], ⟨457, false, (9317/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 3,4, true⟩, [34, 52, 7, 62, 36, 65], ⟨347, false, (481057/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [35, 53, 8, 63, 67, 24], ⟨147, true, (178649/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [13, 53, 57, 16, 34, 15, 73], ⟨236, true, (120183/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (120183/1000000)⟩, ⟨147, true, (178649/1000000)⟩, ⟨347, false, (481057/1000000)⟩, ⟨457, false, (9317/31250)⟩, ⟨156, true, (286007/1000000)⟩, ⟨127, true, (29097/250000)⟩, ⟨367, true, (85613/500000)⟩, ⟨267, true, (39633/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [77, 75, 17], ⟨56, true, (44497/125000)⟩⟩, ⟨.polynomial 55, [73, 32, 20], ⟨245, true, (375347/1000000)⟩⟩, ⟨.polynomial 3, [74, 9, 64], ⟨247, true, (76833/200000)⟩⟩, ⟨.polynomial 56, [8, 10, 60], ⟨126, true, (407553/1000000)⟩⟩, ⟨.polynomial 57, [16, 70, 23], ⟨345, true, (82479/250000)⟩⟩, ⟨.polynomial 4, [17, 11, 67], ⟨347, true, (75447/200000)⟩⟩, ⟨.polynomial 58, [72, 19, 64], ⟨358, true, (7889/25000)⟩⟩, ⟨.polynomial 59, [72, 13, 64], ⟨136, true, (178613/500000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (178613/500000)⟩, ⟨358, true, (7889/25000)⟩, ⟨347, true, (75447/200000)⟩, ⟨345, true, (82479/250000)⟩, ⟨126, true, (407553/1000000)⟩, ⟨247, true, (76833/200000)⟩, ⟨245, true, (375347/1000000)⟩, ⟨56, true, (44497/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [73, 18, 63], ⟨138, true, (8099/20000)⟩⟩, ⟨.polynomial 60, [74, 39, 27], ⟨139, true, (363921/1000000)⟩⟩, ⟨.polynomial 61, [19, 71, 66], ⟨148, true, (179451/500000)⟩⟩, ⟨.polynomial 6, [15, 69, 67], ⟨158, true, (472007/1000000)⟩⟩, ⟨.polynomial 62, [29, 70, 66], ⟨578, true, (44497/125000)⟩⟩, ⟨.polynomial 11, [94, 6, 93, 87, 60], ⟨235, true, (109193/500000)⟩⟩, ⟨.polynomial 12, [37, 82, 88, 83, 51], ⟨234, true, (71917/500000)⟩⟩, ⟨.polynomial 63, [27, 23, 9, 81, 55], ⟨367, true, (88611/500000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (88611/500000)⟩, ⟨234, true, (71917/500000)⟩, ⟨235, true, (109193/500000)⟩, ⟨578, true, (44497/125000)⟩, ⟨158, true, (472007/1000000)⟩, ⟨148, true, (179451/500000)⟩, ⟨139, true, (363921/1000000)⟩, ⟨138, true, (8099/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [1, 25, 88, 85, 58], ⟨346, true, (11411/100000)⟩⟩, ⟨.polynomial 64, [2, 77, 14, 85, 19], ⟨248, true, (19711/125000)⟩⟩, ⟨.polynomial 65, [87, 80, 1, 19, 20], ⟨146, true, (176543/1000000)⟩⟩, ⟨.polynomial 17, [47, 78, 44, 82, 41], ⟨59, true, (42813/250000)⟩⟩, ⟨.polynomial 18, [18, 79, 91, 83, 42], ⟨259, true, (267413/1000000)⟩⟩, ⟨.polynomial 19, [16, 80, 88, 84, 43], ⟨359, true, (287177/1000000)⟩⟩, ⟨.polynomial 66, [91, 81, 12, 86, 43], ⟨149, true, (224697/1000000)⟩⟩, ⟨.polynomial 21, [92, 78, 88, 12, 60], ⟨147, true, (90637/500000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (90637/500000)⟩, ⟨149, true, (224697/1000000)⟩, ⟨359, true, (287177/1000000)⟩, ⟨259, true, (267413/1000000)⟩, ⟨59, true, (42813/250000)⟩, ⟨146, true, (176543/1000000)⟩, ⟨248, true, (19711/125000)⟩, ⟨346, true, (11411/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [91, 79, 89, 12, 61], ⟨157, true, (23393/125000)⟩⟩, ⟨.polynomial 67, [57, 91, 24, 25, 45], ⟨256, true, (83149/500000)⟩⟩, ⟨.polynomial 68, [105, 0, 25, 98, 62], ⟨456, true, (62599/500000)⟩⟩, ⟨.polynomial 69, [105, 51, 104, 24, 30], ⟨27, true, (44251/250000)⟩⟩, ⟨.polynomial 70, [106, 36, 105, 22, 31], ⟨37, true, (209169/1000000)⟩⟩, ⟨.polynomial 71, [107, 4, 106, 5, 32], ⟨17, true, (2873/25000)⟩⟩, ⟨.polynomial 72, [108, 17, 107, 90, 33], ⟨78, true, (198067/1000000)⟩⟩, ⟨.polynomial 73, [17, 110, 97, 60, 31, 59, 80], ⟨256, true, (17409/100000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (17409/100000)⟩, ⟨78, true, (198067/1000000)⟩, ⟨17, true, (2873/25000)⟩, ⟨37, true, (209169/1000000)⟩, ⟨27, true, (44251/250000)⟩, ⟨456, true, (62599/500000)⟩, ⟨256, true, (83149/500000)⟩, ⟨157, true, (23393/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (17409/100000)⟩, ⟨78, true, (198067/1000000)⟩, ⟨17, true, (2873/25000)⟩, ⟨37, true, (209169/1000000)⟩, ⟨27, true, (44251/250000)⟩, ⟨456, true, (62599/500000)⟩, ⟨157, true, (23393/125000)⟩, ⟨147, true, (90637/500000)⟩, ⟨149, true, (224697/1000000)⟩, ⟨359, true, (287177/1000000)⟩, ⟨259, true, (267413/1000000)⟩, ⟨59, true, (42813/250000)⟩, ⟨146, true, (176543/1000000)⟩, ⟨248, true, (19711/125000)⟩, ⟨346, true, (11411/100000)⟩, ⟨367, true, (88611/500000)⟩, ⟨234, true, (71917/500000)⟩, ⟨235, true, (109193/500000)⟩, ⟨139, true, (363921/1000000)⟩, ⟨138, true, (8099/20000)⟩, ⟨136, true, (178613/500000)⟩, ⟨358, true, (7889/25000)⟩, ⟨347, true, (75447/200000)⟩, ⟨126, true, (407553/1000000)⟩, ⟨247, true, (76833/200000)⟩, ⟨245, true, (375347/1000000)⟩, ⟨56, true, (44497/125000)⟩, ⟨236, true, (120183/1000000)⟩, ⟨347, false, (481057/1000000)⟩, ⟨457, false, (9317/31250)⟩, ⟨357, true, (293331/1000000)⟩, ⟨179, true, (12387/100000)⟩, ⟨36, false, (52801/125000)⟩, ⟨135, false, (169751/250000)⟩, ⟨145, false, (153/500)⟩, ⟨45, true, (396093/1000000)⟩, ⟨24, true, (481307/1000000)⟩, ⟨26, false, (77591/200000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨129, false, (232926239767/500000000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (38437/62500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 40, 50, 52, 53, 54, 60, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [60, 78, 8, 77, 64, 2, 34], ⟨79, true, (131481/1000000)⟩⟩, ⟨.polynomial 74, [61, 17, 19, 26, 10, 74, 34], ⟨249, true, (514391/1000000)⟩⟩, ⟨.polynomial 75, [68, 15, 58, 18, 21, 26, 45], ⟨378, true, (23433/100000)⟩⟩, ⟨.polynomial 76, [63, 30, 21, 3, 12, 26, 36], ⟨269, true, (35267/125000)⟩⟩, ⟨.polynomial 25, [39, 75, 81, 2, 82, 14, 55], ⟨457, true, (231121/1000000)⟩⟩, ⟨.polynomial 26, [31, 76, 80, 15, 82, 1, 56], ⟨567, true, (177677/1000000)⟩⟩, ⟨.polynomial 28, [42, 73, 78, 86, 85, 23, 47], ⟨26, true, (158783/500000)⟩⟩, ⟨.polynomial 30, [79, 37, 70, 24, 31, 74, 48], ⟨267, true, (216403/1000000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (216403/1000000)⟩, ⟨26, true, (158783/500000)⟩, ⟨567, true, (177677/1000000)⟩, ⟨457, true, (231121/1000000)⟩, ⟨269, true, (35267/125000)⟩, ⟨378, true, (23433/100000)⟩, ⟨249, true, (514391/1000000)⟩, ⟨79, true, (131481/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [68, 22, 16, 75, 72, 28, 42], ⟨369, true, (211539/1000000)⟩⟩, ⟨.polynomial 32, [26, 21, 76, 82, 36, 74, 49], ⟨256, true, (87169/500000)⟩⟩, ⟨.polynomial 33, [17, 19, 76, 74, 32, 70, 50], ⟨579, true, (126353/1000000)⟩⟩, ⟨.polynomial 78, [92, 69, 38, 13, 4, 77, 43], ⟨127, true, (123089/1000000)⟩⟩, ⟨.polynomial 79, [47, 67, 89, 74, 90, 71, 41], ⟨68, true, (45393/250000)⟩⟩, ⟨.polynomial 37, [94, 2, 30, 12, 93, 84, 66], ⟨379, true, (16663/100000)⟩⟩, ⟨.polynomial 38, [7, 93, 86], ⟨24, true, (251783/500000)⟩⟩, ⟨.polynomial 39, [93, 92, 10], ⟨45, true, (417121/1000000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (417121/1000000)⟩, ⟨24, true, (251783/500000)⟩, ⟨379, true, (16663/100000)⟩, ⟨68, true, (45393/250000)⟩, ⟨127, true, (123089/1000000)⟩, ⟨579, true, (126353/1000000)⟩, ⟨256, true, (87169/500000)⟩, ⟨369, true, (211539/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [95, 3, 78], ⟨48, true, (91893/250000)⟩⟩, ⟨.polynomial 41, [94, 92, 11], ⟨56, true, (363677/1000000)⟩⟩, ⟨.polynomial 81, [20, 93, 76], ⟨16, true, (7523/25000)⟩⟩, ⟨.polynomial 82, [21, 20, 75], ⟨18, true, (405987/1000000)⟩⟩, ⟨.polynomial 42, [92, 10, 25], ⟨245, true, (49067/125000)⟩⟩, ⟨.polynomial 43, [93, 13, 84], ⟨247, true, (402403/1000000)⟩⟩, ⟨.polynomial 83, [10, 14, 80], ⟨126, true, (108123/250000)⟩⟩, ⟨.polynomial 44, [11, 94, 54], ⟨129, true, (339959/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (339959/1000000)⟩, ⟨126, true, (108123/250000)⟩, ⟨247, true, (402403/1000000)⟩, ⟨245, true, (49067/125000)⟩, ⟨18, true, (405987/1000000)⟩, ⟨16, true, (7523/25000)⟩, ⟨56, true, (363677/1000000)⟩, ⟨48, true, (91893/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [38, 91, 29], ⟨345, true, (83077/250000)⟩⟩, ⟨.polynomial 84, [58, 64, 44], ⟨158, false, (329531/500000)⟩⟩, ⟨.polynomial 85, [92, 41, 84], ⟨136, true, (181611/500000)⟩⟩, ⟨.polynomial 47, [93, 24, 83], ⟨138, true, (42033/100000)⟩⟩, ⟨.polynomial 48, [40, 90, 85], ⟨148, true, (362543/1000000)⟩⟩, ⟨.polynomial 86, [23, 88, 84], ⟨578, true, (363677/1000000)⟩⟩, ⟨.polynomial 87, [13, 84], ⟨248, true, (32269/200000)⟩⟩, ⟨.polynomial 88, [11, 69], ⟨13, true, (191613/1000000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (191613/1000000)⟩, ⟨248, true, (32269/200000)⟩, ⟨578, true, (363677/1000000)⟩, ⟨148, true, (362543/1000000)⟩, ⟨138, true, (42033/100000)⟩, ⟨136, true, (181611/500000)⟩, ⟨158, false, (329531/500000)⟩, ⟨345, true, (83077/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [10, 76], ⟨257, true, (202761/1000000)⟩⟩, ⟨.polynomial 51, [49], ⟨123, true, (71917/500000)⟩⟩, ⟨.polynomial 53, [9], ⟨135, false, (166923/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [89, 107, 114, 28, 19, 14], ⟨456, true, (131191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [90, 108, 115, 29, 47, 46, 100], ⟨569, true, (6697/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [90, 4, 114, 41, 91, 81], ⟨247, false, (462819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [91, 5, 115, 42, 114, 14, 98], ⟨179, true, (132187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [90, 110, 38, 43, 119, 56, 48], ⟨357, true, (40237/125000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (40237/125000)⟩, ⟨179, true, (132187/1000000)⟩, ⟨247, false, (462819/1000000)⟩, ⟨569, true, (6697/50000)⟩, ⟨456, true, (131191/1000000)⟩, ⟨135, false, (166923/250000)⟩, ⟨123, true, (71917/500000)⟩, ⟨257, true, (202761/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨357, true, (40237/125000)⟩, ⟨179, true, (132187/1000000)⟩, ⟨247, false, (462819/1000000)⟩, ⟨569, true, (6697/50000)⟩, ⟨456, true, (131191/1000000)⟩, ⟨135, false, (166923/250000)⟩, ⟨123, true, (71917/500000)⟩, ⟨257, true, (202761/1000000)⟩, ⟨13, true, (191613/1000000)⟩, ⟨248, true, (32269/200000)⟩, ⟨578, true, (363677/1000000)⟩, ⟨148, true, (362543/1000000)⟩, ⟨138, true, (42033/100000)⟩, ⟨136, true, (181611/500000)⟩, ⟨158, false, (329531/500000)⟩, ⟨126, true, (108123/250000)⟩, ⟨247, true, (402403/1000000)⟩, ⟨245, true, (49067/125000)⟩, ⟨16, true, (7523/25000)⟩, ⟨56, true, (363677/1000000)⟩, ⟨45, true, (417121/1000000)⟩, ⟨24, true, (251783/500000)⟩, ⟨379, true, (16663/100000)⟩, ⟨68, true, (45393/250000)⟩, ⟨127, true, (123089/1000000)⟩, ⟨256, true, (87169/500000)⟩, ⟨369, true, (211539/1000000)⟩, ⟨267, true, (216403/1000000)⟩, ⟨79, true, (131481/1000000)⟩, ⟨78, true, (198067/1000000)⟩, ⟨17, true, (2873/25000)⟩, ⟨37, true, (209169/1000000)⟩, ⟨27, true, (44251/250000)⟩, ⟨157, true, (23393/125000)⟩, ⟨147, true, (90637/500000)⟩, ⟨359, true, (287177/1000000)⟩, ⟨146, true, (176543/1000000)⟩, ⟨234, true, (71917/500000)⟩, ⟨235, true, (109193/500000)⟩, ⟨358, true, (7889/25000)⟩, ⟨347, false, (481057/1000000)⟩, ⟨36, false, (52801/125000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (77591/200000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨129, false, (232926239767/500000000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 39, 41, 42, 43, 44, 46, 47, 49, 52, 56, 57, 61, 68, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 77, 28, 32, 20, 17, 70], ⟨457, true, (239689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [58, 78, 29, 33, 20, 26, 4], ⟨567, true, (11889/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [57, 2, 84, 33, 56, 47], ⟨378, false, (171183/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 68, 26, 22, 88, 41, 82], ⟨236, true, (61019/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 14, 33, 86, 89, 42, 83], ⟨237, true, (31169/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [55, 9, 30, 83, 84, 80, 44], ⟨368, true, (133781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 42, 21, 84, 43, 82], ⟨346, true, (57389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 41, 31, 23, 44, 83], ⟨347, true, (389689/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (389689/1000000)⟩, ⟨346, true, (57389/500000)⟩, ⟨368, true, (133781/1000000)⟩, ⟨237, true, (31169/250000)⟩, ⟨236, true, (61019/500000)⟩, ⟨378, false, (171183/500000)⟩, ⟨567, true, (11889/62500)⟩, ⟨457, true, (239689/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [57, 42, 32, 24, 14, 54], ⟨137, false, (40027/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 43, 33, 25, 88, 84, 21], ⟨378, true, (16319/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [12, 79, 37, 88, 16, 56, 1], ⟨136, false, (114177/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [59, 12, 88, 35, 7, 24, 37], ⟨367, true, (96917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 46, 84, 4, 47, 82, 78], ⟨579, true, (13943/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, false⟩, [53, 82, 1, 6, 89, 47], ⟨146, true, (88709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [54, 83, 2, 7, 88, 85, 47], ⟨156, true, (72979/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [55, 84, 3, 8, 50, 85, 2], ⟨569, true, (141617/1000000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (141617/1000000)⟩, ⟨156, true, (72979/250000)⟩, ⟨146, true, (88709/500000)⟩, ⟨579, true, (13943/100000)⟩, ⟨367, true, (96917/500000)⟩, ⟨136, false, (114177/250000)⟩, ⟨378, true, (16319/62500)⟩, ⟨137, false, (40027/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 49, 88, 16, 63, 58], ⟨457, false, (73323/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [22, 50, 89, 17, 62, 31], ⟨578, false, (490451/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [7, 82, 6, 90, 53, 84, 2], ⟨579, true, (3561/25000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [63, 81, 9, 91, 95, 30], ⟨147, true, (181901/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [2, 81, 85, 18, 58, 15, 99], ⟨236, true, (61391/500000)⟩⟩, ⟨.polynomial 89, [52, 103, 21], ⟨35, true, (124813/200000)⟩⟩, ⟨.polynomial 2, [105, 104, 21], ⟨45, true, (425689/1000000)⟩⟩, ⟨.polynomial 90, [106, 53, 3], ⟨14, true, (389821/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (389821/1000000)⟩, ⟨45, true, (425689/1000000)⟩, ⟨35, true, (124813/200000)⟩, ⟨236, true, (61391/500000)⟩, ⟨147, true, (181901/1000000)⟩, ⟨579, true, (3561/25000)⟩, ⟨578, false, (490451/1000000)⟩, ⟨457, false, (73323/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (389821/1000000)⟩, ⟨45, true, (425689/1000000)⟩, ⟨35, true, (124813/200000)⟩, ⟨236, true, (61391/500000)⟩, ⟨147, true, (181901/1000000)⟩, ⟨579, true, (3561/25000)⟩, ⟨457, false, (73323/250000)⟩, ⟨569, true, (141617/1000000)⟩, ⟨156, true, (72979/250000)⟩, ⟨146, true, (88709/500000)⟩, ⟨367, true, (96917/500000)⟩, ⟨378, true, (16319/62500)⟩, ⟨346, true, (57389/500000)⟩, ⟨368, true, (133781/1000000)⟩, ⟨378, false, (171183/500000)⟩, ⟨567, true, (11889/62500)⟩, ⟨357, true, (40237/125000)⟩, ⟨179, true, (132187/1000000)⟩, ⟨456, true, (131191/1000000)⟩, ⟨135, false, (166923/250000)⟩, ⟨257, true, (202761/1000000)⟩, ⟨13, true, (191613/1000000)⟩, ⟨248, true, (32269/200000)⟩, ⟨247, true, (402403/1000000)⟩, ⟨16, true, (7523/25000)⟩, ⟨24, true, (251783/500000)⟩, ⟨379, true, (16663/100000)⟩, ⟨127, true, (123089/1000000)⟩, ⟨256, true, (87169/500000)⟩, ⟨157, true, (23393/125000)⟩, ⟨359, true, (287177/1000000)⟩, ⟨347, false, (481057/1000000)⟩, ⟨36, false, (52801/125000)⟩, ⟨145, false, (153/500)⟩, ⟨26, false, (77591/200000)⟩, ⟨138, false, (16880477639/31250000000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨34, false, (64722002437/100000000000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 17, 18, 21, 22, 24, 25, 28, 29, 31, 32, 33, 40, 42, 45, 46, 48, 49, 57, 59, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 54, [72, 70, 15], ⟨56, true, (11757/31250)⟩⟩, ⟨.polynomial 55, [69, 29, 19], ⟨245, true, (398529/1000000)⟩⟩, ⟨.polynomial 91, [25, 29, 6], ⟨124, true, (707393/1000000)⟩⟩, ⟨.polynomial 92, [23, 30, 32], ⟨125, true, (256497/500000)⟩⟩, ⟨.polynomial 57, [16, 67, 22], ⟨345, true, (338969/1000000)⟩⟩, ⟨.polynomial 4, [17, 15, 64], ⟨347, true, (100403/250000)⟩⟩, ⟨.polynomial 58, [69, 19, 61], ⟨358, true, (319781/1000000)⟩⟩, ⟨.polynomial 59, [69, 17, 61], ⟨136, true, (189917/500000)⟩⟩]
def state22 : List Endpoint := [⟨136, true, (189917/500000)⟩, ⟨358, true, (319781/1000000)⟩, ⟨347, true, (100403/250000)⟩, ⟨345, true, (338969/1000000)⟩, ⟨125, true, (256497/500000)⟩, ⟨124, true, (707393/1000000)⟩, ⟨245, true, (398529/1000000)⟩, ⟨56, true, (11757/31250)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [70, 19, 60], ⟨138, true, (6986/15625)⟩⟩, ⟨.polynomial 60, [71, 35, 26], ⟨139, true, (391817/1000000)⟩⟩, ⟨.polynomial 61, [19, 68, 63], ⟨148, true, (181709/500000)⟩⟩, ⟨.polynomial 6, [19, 66, 64], ⟨158, true, (119479/250000)⟩⟩, ⟨.polynomial 62, [27, 67, 63], ⟨578, true, (11757/31250)⟩⟩, ⟨.polynomial 93, [88, 35, 38, 82, 61], ⟨234, true, (18601/125000)⟩⟩, ⟨.polynomial 11, [89, 7, 16, 83, 58], ⟨235, true, (110753/500000)⟩⟩, ⟨.polynomial 94, [90, 6, 36, 84, 59], ⟨123, true, (149897/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (149897/1000000)⟩, ⟨235, true, (110753/500000)⟩, ⟨234, true, (18601/125000)⟩, ⟨578, true, (11757/31250)⟩, ⟨158, true, (119479/250000)⟩, ⟨148, true, (181709/500000)⟩, ⟨139, true, (391817/1000000)⟩, ⟨138, true, (6986/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 95, [79, 78, 32, 8, 35], ⟨367, true, (24509/125000)⟩⟩, ⟨.polynomial 96, [10, 7, 47, 8, 36], ⟨389, true, (94989/250000)⟩⟩, ⟨.polynomial 13, [19, 86, 92, 16, 68], ⟨456, true, (133551/1000000)⟩⟩, ⟨.polynomial 14, [19, 87, 93, 16, 69], ⟨146, true, (35557/200000)⟩⟩, ⟨.polynomial 15, [6, 0, 88, 86, 59], ⟨346, true, (23227/200000)⟩⟩, ⟨.polynomial 64, [7, 78, 44, 86, 52], ⟨248, true, (82049/500000)⟩⟩, ⟨.polynomial 18, [20, 78, 18, 82, 55], ⟨259, true, (277031/1000000)⟩⟩, ⟨.polynomial 19, [18, 79, 87, 83, 56], ⟨359, true, (289929/1000000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (289929/1000000)⟩, ⟨259, true, (277031/1000000)⟩, ⟨248, true, (82049/500000)⟩, ⟨346, true, (23227/200000)⟩, ⟨146, true, (35557/200000)⟩, ⟨456, true, (133551/1000000)⟩, ⟨389, true, (94989/250000)⟩, ⟨367, true, (24509/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [90, 80, 14, 85, 43], ⟨149, true, (23861/100000)⟩⟩, ⟨.polynomial 21, [91, 77, 87, 14, 60], ⟨147, true, (182051/1000000)⟩⟩, ⟨.polynomial 22, [90, 78, 88, 14, 61], ⟨157, true, (188161/1000000)⟩⟩, ⟨.polynomial 69, [100, 47, 99, 50, 33], ⟨27, true, (191891/1000000)⟩⟩, ⟨.polynomial 70, [101, 44, 100, 22, 34], ⟨37, true, (229417/1000000)⟩⟩, ⟨.polynomial 71, [102, 2, 101, 3, 35], ⟨17, true, (11739/100000)⟩⟩, ⟨.polynomial 72, [103, 17, 102, 87, 36], ⟨78, true, (41553/200000)⟩⟩, ⟨.polynomial 97, [25, 83, 93, 88, 45], ⟨147, true, (2311/12500)⟩⟩]
def state25 : List Endpoint := [⟨147, true, (2311/12500)⟩, ⟨78, true, (41553/200000)⟩, ⟨17, true, (11739/100000)⟩, ⟨37, true, (229417/1000000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨157, true, (188161/1000000)⟩, ⟨147, true, (182051/1000000)⟩, ⟨149, true, (23861/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 98, [48, 84, 94, 19, 46], ⟨157, true, (47409/250000)⟩⟩, ⟨.polynomial 73, [18, 107, 96, 58, 36, 34, 79], ⟨256, true, (92471/500000)⟩⟩, ⟨.polynomial 99, [90, 5, 24, 106, 10, 4, 53], ⟨79, true, (68751/500000)⟩⟩, ⟨.polynomial 100, [56, 103, 27, 60, 59, 21, 74], ⟨36, true, (81/250)⟩⟩, ⟨.polynomial 74, [92, 22, 26, 34, 12, 33, 55], ⟨249, true, (561761/1000000)⟩⟩, ⟨.polynomial 75, [99, 15, 89, 23, 28, 60, 76], ⟨378, true, (53351/200000)⟩⟩, ⟨.polynomial 25, [39, 105, 110, 1, 111, 15, 85], ⟨457, true, (24811/100000)⟩⟩, ⟨.polynomial 28, [73, 77, 64, 102, 113, 24, 41], ⟨246, false, (131291/1000000)⟩⟩]
def state26 : List Endpoint := [⟨246, false, (131291/1000000)⟩, ⟨457, true, (24811/100000)⟩, ⟨378, true, (53351/200000)⟩, ⟨249, true, (561761/1000000)⟩, ⟨36, true, (81/250)⟩, ⟨79, true, (68751/500000)⟩, ⟨256, true, (92471/500000)⟩, ⟨157, true, (47409/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨246, false, (131291/1000000)⟩, ⟨457, true, (24811/100000)⟩, ⟨378, true, (53351/200000)⟩, ⟨36, true, (81/250)⟩, ⟨79, true, (68751/500000)⟩, ⟨256, true, (92471/500000)⟩, ⟨157, true, (47409/250000)⟩, ⟨147, true, (2311/12500)⟩, ⟨78, true, (41553/200000)⟩, ⟨17, true, (11739/100000)⟩, ⟨37, true, (229417/1000000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨149, true, (23861/100000)⟩, ⟨359, true, (289929/1000000)⟩, ⟨259, true, (277031/1000000)⟩, ⟨346, true, (23227/200000)⟩, ⟨456, true, (133551/1000000)⟩, ⟨389, true, (94989/250000)⟩, ⟨367, true, (24509/125000)⟩, ⟨123, true, (149897/1000000)⟩, ⟨235, true, (110753/500000)⟩, ⟨234, true, (18601/125000)⟩, ⟨578, true, (11757/31250)⟩, ⟨138, true, (6986/15625)⟩, ⟨136, true, (189917/500000)⟩, ⟨56, true, (11757/31250)⟩, ⟨45, true, (425689/1000000)⟩, ⟨35, true, (124813/200000)⟩, ⟨236, true, (61391/500000)⟩, ⟨579, true, (3561/25000)⟩, ⟨457, false, (73323/250000)⟩, ⟨569, true, (141617/1000000)⟩, ⟨357, true, (40237/125000)⟩, ⟨179, true, (132187/1000000)⟩, ⟨135, false, (166923/250000)⟩, ⟨247, true, (402403/1000000)⟩, ⟨24, true, (251783/500000)⟩, ⟨36, false, (52801/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨45, false, (1052010297/1953125000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 31, 32, 39, 41, 42, 43, 45, 46, 47, 56, 57, 59, 63, 65, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [36, 64, 69, 27, 74, 20, 41], ⟨26, true, (5092/15625)⟩⟩, ⟨.polynomial 30, [70, 33, 61, 21, 36, 65, 42], ⟨267, true, (114231/500000)⟩⟩, ⟨.polynomial 77, [59, 17, 14, 66, 63, 26, 40], ⟨369, true, (111627/500000)⟩⟩, ⟨.polynomial 78, [78, 58, 31, 12, 2, 66, 40], ⟨127, true, (63173/500000)⟩⟩, ⟨.polynomial 79, [30, 57, 76, 63, 77, 60, 34], ⟨68, true, (4849/25000)⟩⟩, ⟨.polynomial 37, [80, 34, 25, 9, 32, 73, 56], ⟨379, true, (86799/500000)⟩⟩, ⟨.polynomial 38, [5, 80, 75], ⟨24, true, (31993/62500)⟩⟩, ⟨.polynomial 101, [17, 79, 39], ⟨35, true, (644313/1000000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (644313/1000000)⟩, ⟨24, true, (31993/62500)⟩, ⟨379, true, (86799/500000)⟩, ⟨68, true, (4849/25000)⟩, ⟨127, true, (63173/500000)⟩, ⟨369, true, (111627/500000)⟩, ⟨267, true, (114231/500000)⟩, ⟨26, true, (5092/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 102, [18, 12, 2], ⟨39, true, (540517/1000000)⟩⟩, ⟨.polynomial 39, [82, 81, 10], ⟨45, true, (43411/100000)⟩⟩, ⟨.polynomial 40, [83, 19, 17], ⟨14, true, (39527/100000)⟩⟩, ⟨.polynomial 80, [85, 6, 70], ⟨48, true, (9499/25000)⟩⟩, ⟨.polynomial 42, [81, 17, 28], ⟨245, true, (411493/1000000)⟩⟩, ⟨.polynomial 103, [48, 9, 20], ⟨124, true, (713629/1000000)⟩⟩, ⟨.polynomial 43, [83, 12, 74], ⟨247, true, (207231/500000)⟩⟩, ⟨.polynomial 83, [11, 13, 70], ⟨126, true, (6997/15625)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (6997/15625)⟩, ⟨247, true, (207231/500000)⟩, ⟨124, true, (713629/1000000)⟩, ⟨245, true, (411493/1000000)⟩, ⟨48, true, (9499/25000)⟩, ⟨14, true, (39527/100000)⟩, ⟨45, true, (43411/100000)⟩, ⟨39, true, (540517/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [12, 84, 49], ⟨129, true, (351533/1000000)⟩⟩, ⟨.polynomial 45, [32, 81, 33], ⟨345, true, (171343/500000)⟩⟩, ⟨.polynomial 104, [58, 81, 25], ⟨347, false, (480231/1000000)⟩⟩, ⟨.polynomial 84, [53, 58, 42], ⟨158, false, (151399/250000)⟩⟩, ⟨.polynomial 85, [83, 38, 75], ⟨136, true, (47759/125000)⟩⟩, ⟨.polynomial 47, [84, 23, 75], ⟨138, true, (90551/200000)⟩⟩, ⟨.polynomial 87, [10, 74], ⟨248, true, (166783/1000000)⟩⟩, ⟨.polynomial 49, [12, 68], ⟨15, true, (11697/62500)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (11697/62500)⟩, ⟨248, true, (166783/1000000)⟩, ⟨138, true, (90551/200000)⟩, ⟨136, true, (47759/125000)⟩, ⟨158, false, (151399/250000)⟩, ⟨347, false, (480231/1000000)⟩, ⟨345, true, (171343/500000)⟩, ⟨129, true, (351533/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [9, 67], ⟨257, true, (208837/1000000)⟩⟩, ⟨.polynomial 53, [7], ⟨135, false, (328657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [78, 95, 100, 25, 16, 13], ⟨456, true, (17127/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [79, 96, 101, 26, 16, 13], ⟨146, true, (179679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [79, 3, 100, 39, 99, 11, 85], ⟨179, true, (16753/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 97, 33, 40, 21, 49, 42], ⟨357, true, (41521/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [79, 98, 34, 41, 33, 58, 27], ⟨367, true, (202941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 99, 35, 42, 21, 18, 92], ⟨457, true, (31541/125000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (31541/125000)⟩, ⟨367, true, (202941/1000000)⟩, ⟨357, true, (41521/125000)⟩, ⟨179, true, (16753/125000)⟩, ⟨146, true, (179679/1000000)⟩, ⟨456, true, (17127/125000)⟩, ⟨135, false, (328657/500000)⟩, ⟨257, true, (208837/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨457, true, (31541/125000)⟩, ⟨367, true, (202941/1000000)⟩, ⟨357, true, (41521/125000)⟩, ⟨179, true, (16753/125000)⟩, ⟨146, true, (179679/1000000)⟩, ⟨456, true, (17127/125000)⟩, ⟨135, false, (328657/500000)⟩, ⟨257, true, (208837/1000000)⟩, ⟨15, true, (11697/62500)⟩, ⟨248, true, (166783/1000000)⟩, ⟨138, true, (90551/200000)⟩, ⟨136, true, (47759/125000)⟩, ⟨158, false, (151399/250000)⟩, ⟨347, false, (480231/1000000)⟩, ⟨126, true, (6997/15625)⟩, ⟨247, true, (207231/500000)⟩, ⟨39, true, (540517/1000000)⟩, ⟨24, true, (31993/62500)⟩, ⟨379, true, (86799/500000)⟩, ⟨68, true, (4849/25000)⟩, ⟨127, true, (63173/500000)⟩, ⟨267, true, (114231/500000)⟩, ⟨246, false, (131291/1000000)⟩, ⟨79, true, (68751/500000)⟩, ⟨256, true, (92471/500000)⟩, ⟨157, true, (47409/250000)⟩, ⟨147, true, (2311/12500)⟩, ⟨78, true, (41553/200000)⟩, ⟨37, true, (229417/1000000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨359, true, (289929/1000000)⟩, ⟨259, true, (277031/1000000)⟩, ⟨389, true, (94989/250000)⟩, ⟨123, true, (149897/1000000)⟩, ⟨235, true, (110753/500000)⟩, ⟨234, true, (18601/125000)⟩, ⟨578, true, (11757/31250)⟩, ⟨56, true, (11757/31250)⟩, ⟨579, true, (3561/25000)⟩, ⟨569, true, (141617/1000000)⟩, ⟨36, false, (52801/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨245, false, (7930226343/15625000000)⟩, ⟨58, false, (49001/62500)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 23, 25, 26, 27, 28, 30, 32, 36, 37, 38, 39, 40, 42, 43, 45, 46, 49, 51, 52, 53, 54, 57, 61, 63, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 69, 23, 29, 37, 24, 39], ⟨567, true, (200219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [51, 3, 73, 29, 55, 36, 47], ⟨247, false, (460589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [52, 4, 74, 30, 51, 44], ⟨378, false, (342053/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 61, 22, 40, 78, 37, 74], ⟨236, true, (124791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 40, 31, 76, 79, 38, 75], ⟨237, true, (63527/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 9, 19, 75, 40, 73], ⟨346, true, (23299/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 10, 20, 76, 77, 73, 16], ⟨368, true, (135699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [52, 33, 27, 22, 52], ⟨127, false, (11513/62500)⟩⟩]
def state31 : List Endpoint := [⟨127, false, (11513/62500)⟩, ⟨368, true, (135699/1000000)⟩, ⟨346, true, (23299/200000)⟩, ⟨237, true, (63527/500000)⟩, ⟨236, true, (124791/1000000)⟩, ⟨378, false, (342053/1000000)⟩, ⟨247, false, (460589/1000000)⟩, ⟨567, true, (200219/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 34, 28, 23, 41, 51], ⟨137, false, (142859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [7, 70, 30, 79, 54, 1], ⟨126, false, (504323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [8, 71, 31, 80, 43, 53, 1], ⟨136, false, (225271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,7, false⟩, [9, 72, 32, 81, 6, 24], ⟨367, false, (52129/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,4, true⟩, [56, 17, 77, 6, 56], ⟨346, false, (9687/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [26, 74, 14, 7, 43, 75, 51], ⟨569, true, (143129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,6, false⟩, [20, 39, 78, 16, 79, 25], ⟨367, true, (103117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [21, 40, 79, 17, 59, 56], ⟨457, false, (29061/100000)⟩⟩]
def state32 : List Endpoint := [⟨457, false, (29061/100000)⟩, ⟨367, true, (103117/500000)⟩, ⟨569, true, (143129/1000000)⟩, ⟨346, false, (9687/62500)⟩, ⟨367, false, (52129/200000)⟩, ⟨136, false, (225271/500000)⟩, ⟨126, false, (504323/1000000)⟩, ⟨137, false, (142859/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [22, 41, 80, 18, 22], ⟨157, false, (116073/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, false⟩, [23, 42, 81, 19, 59, 29], ⟨578, false, (228137/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [7, 75, 3, 82, 53, 63, 40], ⟨247, false, (456457/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,6, true⟩, [8, 76, 4, 83, 15, 9], ⟨267, false, (135181/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 77, 5, 84, 63, 7], ⟨347, false, (477129/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [10, 78, 6, 85, 27, 86], ⟨357, false, (73351/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 79, 7, 86, 52, 81, 8], ⟨579, true, (143997/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [5, 78, 81, 22, 57, 18, 94], ⟨236, true, (126133/1000000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (126133/1000000)⟩, ⟨579, true, (143997/1000000)⟩, ⟨357, false, (73351/200000)⟩, ⟨347, false, (477129/1000000)⟩, ⟨267, false, (135181/500000)⟩, ⟨247, false, (456457/1000000)⟩, ⟨578, false, (228137/500000)⟩, ⟨157, false, (116073/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 105, [53, 96, 31], ⟨25, true, (15429/31250)⟩⟩, ⟨.polynomial 89, [53, 97, 27], ⟨35, true, (130917/200000)⟩⟩, ⟨.polynomial 2, [99, 98, 26], ⟨45, true, (54791/125000)⟩⟩, ⟨.polynomial 55, [97, 51, 32], ⟨245, true, (207479/500000)⟩⟩, ⟨.polynomial 91, [43, 48, 54], ⟨124, true, (90711/125000)⟩⟩, ⟨.polynomial 92, [36, 49, 54], ⟨125, true, (524819/1000000)⟩⟩, ⟨.polynomial 57, [24, 95, 35], ⟨345, true, (346511/1000000)⟩⟩, ⟨.polynomial 4, [25, 16, 92], ⟨347, true, (415729/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (415729/1000000)⟩, ⟨345, true, (346511/1000000)⟩, ⟨125, true, (524819/1000000)⟩, ⟨124, true, (90711/125000)⟩, ⟨245, true, (207479/500000)⟩, ⟨45, true, (54791/125000)⟩, ⟨35, true, (130917/200000)⟩, ⟨25, true, (15429/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (415729/1000000)⟩, ⟨345, true, (346511/1000000)⟩, ⟨125, true, (524819/1000000)⟩, ⟨124, true, (90711/125000)⟩, ⟨245, true, (207479/500000)⟩, ⟨45, true, (54791/125000)⟩, ⟨35, true, (130917/200000)⟩, ⟨25, true, (15429/31250)⟩, ⟨236, true, (126133/1000000)⟩, ⟨579, true, (143997/1000000)⟩, ⟨357, false, (73351/200000)⟩, ⟨347, false, (477129/1000000)⟩, ⟨267, false, (135181/500000)⟩, ⟨247, false, (456457/1000000)⟩, ⟨157, false, (116073/500000)⟩, ⟨457, false, (29061/100000)⟩, ⟨367, true, (103117/500000)⟩, ⟨569, true, (143129/1000000)⟩, ⟨367, false, (52129/200000)⟩, ⟨126, false, (504323/1000000)⟩, ⟨368, true, (135699/1000000)⟩, ⟨237, true, (63527/500000)⟩, ⟨378, false, (342053/1000000)⟩, ⟨567, true, (200219/1000000)⟩, ⟨357, true, (41521/125000)⟩, ⟨179, true, (16753/125000)⟩, ⟨135, false, (328657/500000)⟩, ⟨15, true, (11697/62500)⟩, ⟨248, true, (166783/1000000)⟩, ⟨126, true, (6997/15625)⟩, ⟨247, true, (207231/500000)⟩, ⟨39, true, (540517/1000000)⟩, ⟨24, true, (31993/62500)⟩, ⟨379, true, (86799/500000)⟩, ⟨147, true, (2311/12500)⟩, ⟨78, true, (41553/200000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨259, true, (277031/1000000)⟩, ⟨389, true, (94989/250000)⟩, ⟨36, false, (52801/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨345, false, (24063/62500)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨39, false, (41841636931/62500000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (3023617319/12500000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (38437/62500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 25, 27, 29, 31, 34, 35, 38, 40, 41, 46, 47, 48, 49, 50, 58, 59, 61, 63, 64, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [62, 20, 55], ⟨358, true, (321699/1000000)⟩⟩, ⟨.polynomial 59, [62, 17, 55], ⟨136, true, (196117/500000)⟩⟩, ⟨.polynomial 60, [63, 35, 27], ⟨139, true, (200311/500000)⟩⟩, ⟨.polynomial 62, [26, 58, 55], ⟨578, true, (386219/1000000)⟩⟩, ⟨.polynomial 93, [75, 32, 36, 71, 53], ⟨234, true, (9493/62500)⟩⟩, ⟨.polynomial 106, [12, 70, 41, 42, 53], ⟨257, true, (41807/200000)⟩⟩, ⟨.polynomial 11, [77, 5, 12, 73, 52], ⟨235, true, (229119/1000000)⟩⟩, ⟨.polynomial 107, [78, 45, 38, 74, 53], ⟨239, true, (216021/1000000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (216021/1000000)⟩, ⟨235, true, (229119/1000000)⟩, ⟨257, true, (41807/200000)⟩, ⟨234, true, (9493/62500)⟩, ⟨578, true, (386219/1000000)⟩, ⟨139, true, (200311/500000)⟩, ⟨136, true, (196117/500000)⟩, ⟨358, true, (321699/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 13, [13, 74, 78, 12, 59], ⟨456, true, (138261/1000000)⟩⟩, ⟨.polynomial 108, [12, 67, 75, 43, 22], ⟨146, true, (92761/500000)⟩⟩, ⟨.polynomial 17, [15, 66, 37, 69, 50], ⟨59, true, (11881/62500)⟩⟩, ⟨.polynomial 18, [15, 67, 13, 70, 51], ⟨259, true, (142809/500000)⟩⟩, ⟨.polynomial 19, [13, 68, 75, 71, 52], ⟨359, true, (292221/1000000)⟩⟩, ⟨.polynomial 109, [21, 3, 79, 11, 32], ⟨346, true, (118729/1000000)⟩⟩, ⟨.polynomial 110, [80, 68, 43, 72, 26], ⟨146, true, (46507/250000)⟩⟩, ⟨.polynomial 69, [84, 9, 83, 45, 30], ⟨27, true, (199529/1000000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (199529/1000000)⟩, ⟨146, true, (46507/250000)⟩, ⟨346, true, (118729/1000000)⟩, ⟨359, true, (292221/1000000)⟩, ⟨259, true, (142809/500000)⟩, ⟨59, true, (11881/62500)⟩, ⟨146, true, (92761/500000)⟩, ⟨456, true, (138261/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [85, 40, 84, 16, 31], ⟨37, true, (239339/1000000)⟩⟩, ⟨.polynomial 111, [0, 70, 52, 78, 39], ⟨17, true, (60781/500000)⟩⟩, ⟨.polynomial 112, [87, 41, 86, 76, 33], ⟨67, true, (46917/500000)⟩⟩, ⟨.polynomial 72, [88, 15, 87, 76, 34], ⟨78, true, (212881/1000000)⟩⟩, ⟨.polynomial 97, [20, 73, 81, 77, 42], ⟨147, true, (23611/125000)⟩⟩, ⟨.polynomial 113, [45, 75, 82, 44, 35], ⟨367, true, (213279/1000000)⟩⟩, ⟨.polynomial 98, [46, 75, 83, 18, 36], ⟨378, true, (17987/62500)⟩⟩, ⟨.polynomial 98, [47, 76, 84, 19, 45], ⟨157, true, (4883/25000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (4883/25000)⟩, ⟨378, true, (17987/62500)⟩, ⟨367, true, (213279/1000000)⟩, ⟨147, true, (23611/125000)⟩, ⟨78, true, (212881/1000000)⟩, ⟨67, true, (46917/500000)⟩, ⟨17, true, (60781/500000)⟩, ⟨37, true, (239339/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 114, [45, 13, 89, 30, 16, 92, 74], ⟨379, true, (179359/1000000)⟩⟩, ⟨.polynomial 99, [81, 8, 22, 93, 12, 7, 51], ⟨79, true, (144587/1000000)⟩⟩, ⟨.polynomial 74, [82, 21, 23, 30, 13, 29, 52], ⟨249, true, (597017/1000000)⟩⟩, ⟨.polynomial 115, [33, 92, 14, 11, 16, 48, 72], ⟨257, true, (26763/125000)⟩⟩, ⟨.polynomial 25, [33, 93, 96, 1, 97, 16, 76], ⟨457, true, (32399/125000)⟩⟩, ⟨.polynomial 28, [61, 91, 95, 35, 99, 22, 72], ⟨26, true, (33711/100000)⟩⟩, ⟨.polynomial 30, [96, 54, 88, 23, 60, 92, 73], ⟨267, true, (47139/200000)⟩⟩, ⟨.polynomial 116, [91, 6, 87, 31, 90, 92, 41], ⟨149, true, (49459/200000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (49459/200000)⟩, ⟨267, true, (47139/200000)⟩, ⟨26, true, (33711/100000)⟩, ⟨457, true, (32399/125000)⟩, ⟨257, true, (26763/125000)⟩, ⟨249, true, (597017/1000000)⟩, ⟨79, true, (144587/1000000)⟩, ⟨379, true, (179359/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨149, true, (49459/200000)⟩, ⟨267, true, (47139/200000)⟩, ⟨26, true, (33711/100000)⟩, ⟨457, true, (32399/125000)⟩, ⟨257, true, (26763/125000)⟩, ⟨79, true, (144587/1000000)⟩, ⟨157, true, (4883/25000)⟩, ⟨378, true, (17987/62500)⟩, ⟨367, true, (213279/1000000)⟩, ⟨147, true, (23611/125000)⟩, ⟨78, true, (212881/1000000)⟩, ⟨67, true, (46917/500000)⟩, ⟨17, true, (60781/500000)⟩, ⟨37, true, (239339/1000000)⟩, ⟨27, true, (199529/1000000)⟩, ⟨146, true, (46507/250000)⟩, ⟨346, true, (118729/1000000)⟩, ⟨359, true, (292221/1000000)⟩, ⟨259, true, (142809/500000)⟩, ⟨456, true, (138261/1000000)⟩, ⟨235, true, (229119/1000000)⟩, ⟨234, true, (9493/62500)⟩, ⟨347, true, (415729/1000000)⟩, ⟨35, true, (130917/200000)⟩, ⟨236, true, (126133/1000000)⟩, ⟨579, true, (143997/1000000)⟩, ⟨347, false, (477129/1000000)⟩, ⟨569, true, (143129/1000000)⟩, ⟨367, false, (52129/200000)⟩, ⟨567, true, (200219/1000000)⟩, ⟨357, true, (41521/125000)⟩, ⟨179, true, (16753/125000)⟩, ⟨247, true, (207231/500000)⟩, ⟨36, false, (52801/125000)⟩, ⟨358, false, (24063/62500)⟩, ⟨134, false, (9476382681/12500000000)⟩, ⟨124, false, (39177472431/50000000000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨25, false, (586079767089/1000000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 27, 32, 38, 40, 41, 43, 49, 50, 55, 56, 57, 62, 71, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 117, [20, 48, 51, 32, 24, 3, 26], ⟨256, true, (193963/1000000)⟩⟩, ⟨.polynomial 78, [60, 46, 25, 13, 3, 51, 34], ⟨127, true, (65497/500000)⟩⟩, ⟨.polynomial 118, [23, 45, 54, 3, 57, 50, 30], ⟨248, true, (6859/40000)⟩⟩, ⟨.polynomial 37, [62, 28, 23, 8, 26, 56, 44], ⟨379, true, (45811/250000)⟩⟩, ⟨.polynomial 38, [6, 62, 58], ⟨24, true, (52311/100000)⟩⟩, ⟨.polynomial 119, [19, 61, 9], ⟨25, true, (506633/1000000)⟩⟩, ⟨.polynomial 101, [19, 62, 36], ⟨35, true, (664507/1000000)⟩⟩, ⟨.polynomial 39, [64, 63, 10], ⟨45, true, (55649/125000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (55649/125000)⟩, ⟨35, true, (664507/1000000)⟩, ⟨25, true, (506633/1000000)⟩, ⟨24, true, (52311/100000)⟩, ⟨379, true, (45811/250000)⟩, ⟨248, true, (6859/40000)⟩, ⟨127, true, (65497/500000)⟩, ⟨256, true, (193963/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [64, 19, 37], ⟨56, true, (387053/1000000)⟩⟩, ⟨.polynomial 42, [63, 8, 28], ⟨245, true, (53153/125000)⟩⟩, ⟨.polynomial 43, [64, 11, 58], ⟨247, true, (84339/200000)⟩⟩, ⟨.polynomial 83, [9, 12, 56], ⟨126, true, (459689/1000000)⟩⟩, ⟨.polynomial 45, [28, 63, 31], ⟨345, true, (34999/100000)⟩⟩, ⟨.polynomial 104, [35, 63, 22], ⟨134, true, (697617/1000000)⟩⟩, ⟨.polynomial 120, [44, 64, 20], ⟨135, true, (77561/125000)⟩⟩, ⟨.polynomial 85, [65, 23, 60], ⟨136, true, (399279/1000000)⟩⟩]
def state40 : List Endpoint := [⟨136, true, (399279/1000000)⟩, ⟨135, true, (77561/125000)⟩, ⟨134, true, (697617/1000000)⟩, ⟨345, true, (34999/100000)⟩, ⟨126, true, (459689/1000000)⟩, ⟨247, true, (84339/200000)⟩, ⟨245, true, (53153/125000)⟩, ⟨56, true, (387053/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [66, 23, 60], ⟨138, true, (7403/15625)⟩⟩, ⟨.polynomial 121, [67, 13, 48], ⟨139, true, (102567/250000)⟩⟩, ⟨.polynomial 52, [4], ⟨145, false, (302383/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨135, false, (65001/100000)⟩⟩, ⟨.polynomial 53, [5], ⟨345, false, (47439/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 75, 79, 23, 13, 11], ⟨456, true, (35259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,5, false⟩, [61, 75, 27, 36, 16, 40], ⟨257, true, (109823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [62, 76, 28, 37, 16, 43, 40], ⟨357, true, (341113/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (341113/1000000)⟩, ⟨257, true, (109823/500000)⟩, ⟨456, true, (35259/250000)⟩, ⟨345, false, (47439/125000)⟩, ⟨135, false, (65001/100000)⟩, ⟨145, false, (302383/1000000)⟩, ⟨139, true, (102567/250000)⟩, ⟨138, true, (7403/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [63, 77, 29, 38, 16, 14, 73], ⟨457, true, (65863/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [64, 78, 30, 39, 16, 24, 52], ⟨567, true, (206497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [64, 2, 82, 39, 63, 60], ⟨378, false, (341899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 42, 15, 81, 48, 13], ⟨346, true, (118861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 43, 16, 82, 83, 80, 11], ⟨368, true, (34549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, false⟩, [8, 7, 80, 1, 64, 9], ⟨136, false, (221261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [9, 8, 81, 2, 12, 30, 77], ⟨169, true, (124357/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,6, false⟩, [11, 37, 81, 7, 82, 15], ⟨367, true, (5571/25000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (5571/25000)⟩, ⟨169, true, (124357/500000)⟩, ⟨136, false, (221261/500000)⟩, ⟨368, true, (34549/250000)⟩, ⟨346, true, (118861/1000000)⟩, ⟨378, false, (341899/1000000)⟩, ⟨567, true, (206497/1000000)⟩, ⟨457, true, (65863/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨367, true, (5571/25000)⟩, ⟨169, true, (124357/500000)⟩, ⟨136, false, (221261/500000)⟩, ⟨368, true, (34549/250000)⟩, ⟨346, true, (118861/1000000)⟩, ⟨378, false, (341899/1000000)⟩, ⟨567, true, (206497/1000000)⟩, ⟨457, true, (65863/250000)⟩, ⟨357, true, (341113/1000000)⟩, ⟨257, true, (109823/500000)⟩, ⟨456, true, (35259/250000)⟩, ⟨345, false, (47439/125000)⟩, ⟨135, false, (65001/100000)⟩, ⟨145, false, (302383/1000000)⟩, ⟨139, true, (102567/250000)⟩, ⟨247, true, (84339/200000)⟩, ⟨24, true, (52311/100000)⟩, ⟨379, true, (45811/250000)⟩, ⟨248, true, (6859/40000)⟩, ⟨157, true, (4883/25000)⟩, ⟨78, true, (212881/1000000)⟩, ⟨37, true, (239339/1000000)⟩, ⟨27, true, (199529/1000000)⟩, ⟨259, true, (142809/500000)⟩, ⟨38, false, (24767240587/62500000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨28, false, (103886301337/250000000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 27, 28, 29, 38, 42, 45, 46, 50, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [12, 19, 36, 8, 11, 13], ⟨457, false, (142369/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [3, 32, 1, 37, 15, 2], ⟨179, true, (138491/1000000)⟩⟩, ⟨.polynomial 105, [24, 43, 11], ⟨25, true, (20487/40000)⟩⟩, ⟨.polynomial 89, [24, 44, 11], ⟨35, true, (168363/250000)⟩⟩, ⟨.polynomial 2, [46, 45, 11], ⟨45, true, (112363/250000)⟩⟩, ⟨.polynomial 57, [9, 42, 15], ⟨345, true, (352897/1000000)⟩⟩, ⟨.polynomial 4, [10, 6, 40], ⟨347, true, (434701/1000000)⟩⟩, ⟨.polynomial 122, [15, 43, 26], ⟨135, true, (629433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨135, true, (629433/1000000)⟩, ⟨347, true, (434701/1000000)⟩, ⟨345, true, (352897/1000000)⟩, ⟨45, true, (112363/250000)⟩, ⟨35, true, (168363/250000)⟩, ⟨25, true, (20487/40000)⟩, ⟨179, true, (138491/1000000)⟩, ⟨457, false, (142369/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 58, [45, 11, 40], ⟨358, true, (81049/250000)⟩⟩, ⟨.polynomial 60, [45, 26, 7], ⟨139, true, (82947/200000)⟩⟩, ⟨.polynomial 62, [16, 42, 39], ⟨578, true, (392497/1000000)⟩⟩, ⟨.polynomial 93, [54, 29, 27, 51, 38], ⟨234, true, (155449/1000000)⟩⟩, ⟨.polynomial 106, [9, 50, 34, 35, 38], ⟨257, true, (110367/500000)⟩⟩, ⟨.polynomial 11, [56, 4, 9, 53, 37], ⟨235, true, (234133/1000000)⟩⟩, ⟨.polynomial 19, [8, 47, 6, 49, 27], ⟨359, true, (151061/500000)⟩⟩, ⟨.polynomial 69, [57, 2, 56, 30, 14], ⟨27, true, (209827/1000000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (209827/1000000)⟩, ⟨359, true, (151061/500000)⟩, ⟨235, true, (234133/1000000)⟩, ⟨257, true, (110367/500000)⟩, ⟨234, true, (155449/1000000)⟩, ⟨578, true, (392497/1000000)⟩, ⟨139, true, (82947/200000)⟩, ⟨358, true, (81049/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 70, [58, 24, 57, 9, 15], ⟨37, true, (253393/1000000)⟩⟩, ⟨.polynomial 111, [0, 47, 37, 53, 22], ⟨17, true, (126831/1000000)⟩⟩, ⟨.polynomial 98, [26, 48, 54, 7, 23], ⟨157, true, (199549/1000000)⟩⟩, ⟨.polynomial 99, [52, 2, 9, 60, 4, 1, 31], ⟨79, true, (77271/500000)⟩⟩, ⟨.polynomial 123, [4, 5, 58, 16, 0, 6, 46], ⟨357, true, (42779/125000)⟩⟩, ⟨.polynomial 30, [60, 0, 55, 7, 36, 58, 32], ⟨267, true, (7643/31250)⟩⟩, ⟨.polynomial 124, [48, 21, 6, 57, 60, 17, 2], ⟨245, false, (119133/250000)⟩⟩, ⟨.polynomial 101, [6, 64, 2], ⟨35, true, (5509/8000)⟩⟩]
def state45 : List Endpoint := [⟨35, true, (5509/8000)⟩, ⟨245, false, (119133/250000)⟩, ⟨267, true, (7643/31250)⟩, ⟨357, true, (42779/125000)⟩, ⟨79, true, (77271/500000)⟩, ⟨157, true, (199549/1000000)⟩, ⟨17, true, (126831/1000000)⟩, ⟨37, true, (253393/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨35, true, (5509/8000)⟩, ⟨245, false, (119133/250000)⟩, ⟨267, true, (7643/31250)⟩, ⟨357, true, (42779/125000)⟩, ⟨79, true, (77271/500000)⟩, ⟨157, true, (199549/1000000)⟩, ⟨37, true, (253393/1000000)⟩, ⟨27, true, (209827/1000000)⟩, ⟨359, true, (151061/500000)⟩, ⟨235, true, (234133/1000000)⟩, ⟨234, true, (155449/1000000)⟩, ⟨35, false, (145467/200000)⟩, ⟨29, false, (14811545289/31250000000)⟩, ⟨24, false, (143488656801/250000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 49, 50, 52, 58, 60, 61, 62, 63, 65] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 120, [3, 15, 5], ⟨135, true, (634781/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨345, false, (365219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [14, 19, 6, 9, 2, 11, 10], ⟨357, true, (35341/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [14, 0, 22, 9, 16, 13, 4], ⟨247, false, (1787/4000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [0, 18, 6, 22, 13, 2, 1], ⟨356, false, (18171/200000)⟩⟩]
def state46 : List Endpoint := [⟨356, false, (18171/200000)⟩, ⟨247, false, (1787/4000)⟩, ⟨357, true, (35341/100000)⟩, ⟨345, false, (365219/1000000)⟩, ⟨135, true, (634781/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR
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
  exact false_of_endpoints (index := areaIndex (3,5,6))
    (l := 21) (u := 0) (low := (93/1000)) (high := (18171/200000))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRmmmppmmmp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hFPR hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmmmpm
