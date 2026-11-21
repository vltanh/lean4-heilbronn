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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpm

/-! The scalar contradiction of the RE/HA route Rmpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1366177063101/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3710910751771/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-661277999611/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((48800741/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-59380723769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((11863224203/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2638165590239/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-36084161759/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9019217/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10770472288429/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31148350067/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((17023476010697/25100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨139, false, (17023476010697/25100000000000)⟩, ⟨136, false, (1013386350526607/1575025000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨36, false, (1778931/3137500)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨25, false, (16414027662493/25100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (17023476010697/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((17023476010697/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (1013386350526607/1575025000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((1013386350526607/1575025000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (12632203/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((12632203/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5195070373/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5195070373/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5236745409/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5236745409/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (12038020531/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((12038020531/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16414027662493/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16414027662493/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (540823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-540823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (1105029627/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1105029627/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (542330973337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-542330973337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (11028143763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11028143763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 1 6
def clause : Clause := [[(1,[135, 26]), (-1,[156, 23]), (-1,[136, 25]), (-1,[356, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (1,[156, 234]), (-1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 9 3 4 1 6
def clause : Clause := [[(1,[134, 569]), (-1,[146, 359]), (-1,[136, 459]), (-1,[346, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(-1,[235, 137]), (-1,[123, 357]), (1,[237, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 9 3 1 6 7
def clause : Clause := [[(-1,[136, 279]), (-1,[167, 239]), (1,[367, 129]), (-1,[137, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(-1,[46, 359]), (1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 6 0 2 3 9
def clause : Clause := [[(-1,[23, 469]), (1,[239, 46]), (-1,[39, 246]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,2,4,1,6⟩
def clause : Clause := [[(1,[245, 156]), (-1,[125, 456]), (-1,[256, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(-1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 6 2 3 1 9
def clause : Clause := [[(-1,[123, 569]), (-1,[139, 256]), (-1,[129, 356]), (1,[239, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (1,[247, 129]), (-1,[249, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨2,5,1,7,9⟩
def clause : Clause := [[(-1,[125, 279]), (1,[257, 129]), (-1,[259, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [[(1,[245, 467]), (-1,[246, 457]), (-1,[247, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(1,[235, 567]), (-1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [[(-1,[145, 567]), (-1,[456, 157]), (1,[457, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (-1,[246, 356]), (1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (1,[256, 467]), (-1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(-1,[27, 157]), (-1,[57, 127]), (1,[17, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(-1,[27, 567]), (-1,[57, 267]), (1,[67, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(1,[27, 179]), (-1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(1,[47, 567]), (-1,[57, 467]), (-1,[67, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(-1,[237, 567]), (-1,[257, 367]), (1,[267, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (1,[127, 367]), (-1,[267, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(1,[257, 179]), (-1,[127, 579]), (-1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(1,[39, 579]), (-1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 2 3 5 6 7
def clause : Clause := [[(-1,[356, 27]), (-1,[567, 23]), (-1,[367, 25]), (1,[357, 26])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(-1,[234, 57]), (-1,[347, 25]), (1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(1,[357, 19]), (1,[579, 13]), (-1,[379, 15]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(1,[125, 67]), (-1,[156, 27]), (-1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 7 4 5 1 6
def clause : Clause := [[(-1,[145, 67]), (1,[156, 47]), (-1,[146, 57]), (-1,[456, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(1,[125, 69]), (-1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [[(-1,[145, 69]), (1,[156, 49]), (-1,[146, 59]), (-1,[456, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 4 5 1 6 7
def clause : Clause := [[(-1,[156, 247]), (-1,[167, 245]), (1,[567, 124]), (-1,[157, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 2 6 0 3 4 7
def clause : Clause := [[(1,[34, 267]), (-1,[347, 26]), (-1,[47, 236]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 6 0 3 5 7
def clause : Clause := [[(1,[35, 267]), (-1,[357, 26]), (-1,[57, 236]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (-1,[359, 246]), (1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 2 7 4 5 1 6
def clause : Clause := [[(-1,[145, 267]), (1,[156, 247]), (-1,[146, 257]), (-1,[456, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 43, 38], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [3, 41, 39], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [4, 39, 30], ⟨357, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [71, 64, 69, 66, 24], ⟨13, true, (29201/250000)⟩⟩, ⟨.polynomial 4, [72, 63, 68, 67, 19], ⟨25, true, (853/4000)⟩⟩, ⟨.polynomial 5, [73, 49, 1, 59, 24], ⟨123, true, (14693/125000)⟩⟩, ⟨.polynomial 6, [69, 44, 2, 46, 8], ⟨36, true, (2891/15625)⟩⟩, ⟨.polynomial 7, [52, 45, 51, 47, 9], ⟨346, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (2259/20000)⟩, ⟨36, true, (2891/15625)⟩, ⟨123, true, (14693/125000)⟩, ⟨25, true, (853/4000)⟩, ⟨13, true, (29201/250000)⟩, ⟨357, false, (138099/200000)⟩, ⟨156, false, (100899/200000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 0, 57, 52, 18], ⟨146, true, (47587/250000)⟩⟩, ⟨.polynomial 9, [75, 50, 70, 3, 14], ⟨13, true, (118041/1000000)⟩⟩, ⟨.polynomial 10, [51, 1, 48, 44, 13], ⟨156, true, (190029/1000000)⟩⟩, ⟨.polynomial 11, [55, 35, 48, 2, 12], ⟨147, true, (5113/40000)⟩⟩, ⟨.polynomial 12, [61, 50, 60, 4, 11], ⟨236, true, (14237/125000)⟩⟩, ⟨.polynomial 13, [2, 81, 51, 8, 53, 79, 15], ⟨26, true, (97911/1000000)⟩⟩, ⟨.polynomial 14, [6, 9, 63, 77, 1, 76, 24], ⟨56, true, (71443/500000)⟩⟩, ⟨.polynomial 15, [53, 75, 39, 78, 52, 0, 27], ⟨367, true, (135869/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (135869/1000000)⟩, ⟨56, true, (71443/500000)⟩, ⟨26, true, (97911/1000000)⟩, ⟨236, true, (14237/125000)⟩, ⟨147, true, (5113/40000)⟩, ⟨156, true, (190029/1000000)⟩, ⟨13, true, (118041/1000000)⟩, ⟨146, true, (47587/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 73, 57, 81, 10, 76, 21], ⟨37, true, (122993/1000000)⟩⟩, ⟨.polynomial 17, [58, 66, 55, 68, 57, 67, 27], ⟨156, true, (248147/1000000)⟩⟩, ⟨.polynomial 17, [59, 67, 56, 69, 58, 68, 16], ⟨234, true, (324631/1000000)⟩⟩, ⟨.polynomial 18, [86, 59, 68, 82, 5, 64, 28], ⟨46, true, (104661/1000000)⟩⟩, ⟨.polynomial 19, [70, 60, 68, 65, 69, 61, 29], ⟨146, true, (3098/15625)⟩⟩, ⟨.polynomial 19, [71, 61, 69, 66, 70, 62, 20], ⟨235, true, (73983/250000)⟩⟩, ⟨.polynomial 20, [84, 60, 55, 12, 2, 63, 25], ⟨56, true, (6027/40000)⟩⟩, ⟨.polynomial 21, [85, 60, 55, 13, 83, 67, 25], ⟨47, true, (26147/250000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (26147/250000)⟩, ⟨56, true, (6027/40000)⟩, ⟨235, true, (73983/250000)⟩, ⟨146, true, (3098/15625)⟩, ⟨46, true, (104661/1000000)⟩, ⟨234, true, (324631/1000000)⟩, ⟨156, true, (248147/1000000)⟩, ⟨37, true, (122993/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [75, 62, 57, 18, 73, 65, 27], ⟨256, true, (7097/50000)⟩⟩, ⟨.polynomial 23, [93, 58, 88, 74, 20, 17, 34], ⟨46, true, (13807/125000)⟩⟩, ⟨.polynomial 24, [5, 65, 64, 56, 18, 53, 29], ⟨569, true, (1047/10000)⟩⟩, ⟨.polynomial 25, [90, 51, 67, 84, 4, 64, 43], ⟨157, true, (128923/1000000)⟩⟩, ⟨.polynomial 26, [91, 50, 88, 64, 11, 54, 25], ⟨68, true, (20427/200000)⟩⟩, ⟨.polynomial 27, [97, 54, 7, 84, 92, 75, 50], ⟨379, true, (66219/500000)⟩⟩, ⟨.polynomial 28, [13, 85, 0], ⟨39, true, (348431/1000000)⟩⟩, ⟨.polynomial 29, [5, 2, 60], ⟨48, true, (305591/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (305591/1000000)⟩, ⟨39, true, (348431/1000000)⟩, ⟨379, true, (66219/500000)⟩, ⟨68, true, (20427/200000)⟩, ⟨157, true, (128923/1000000)⟩, ⟨569, true, (1047/10000)⟩, ⟨46, true, (13807/125000)⟩, ⟨256, true, (7097/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [92, 89, 4], ⟨15, true, (314923/1000000)⟩⟩, ⟨.polynomial 31, [20, 8, 73], ⟨235, true, (87209/250000)⟩⟩, ⟨.polynomial 32, [36, 74, 16], ⟨136, false, (133837/250000)⟩⟩, ⟨.polynomial 33, [75, 70, 8], ⟨359, true, (2907/10000)⟩⟩, ⟨.polynomial 34, [73, 20, 60], ⟨136, true, (321869/1000000)⟩⟩, ⟨.polynomial 35, [74, 7, 60], ⟨139, true, (159219/500000)⟩⟩, ⟨.polynomial 36, [19], ⟨123, true, (324631/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨13, true, (314923/1000000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (314923/1000000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨139, true, (159219/500000)⟩, ⟨136, true, (321869/1000000)⟩, ⟨359, true, (2907/10000)⟩, ⟨136, false, (133837/250000)⟩, ⟨235, true, (87209/250000)⟩, ⟨15, true, (314923/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (314923/1000000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨139, true, (159219/500000)⟩, ⟨136, true, (321869/1000000)⟩, ⟨359, true, (2907/10000)⟩, ⟨136, false, (133837/250000)⟩, ⟨235, true, (87209/250000)⟩, ⟨48, true, (305591/1000000)⟩, ⟨39, true, (348431/1000000)⟩, ⟨379, true, (66219/500000)⟩, ⟨68, true, (20427/200000)⟩, ⟨46, true, (13807/125000)⟩, ⟨256, true, (7097/50000)⟩, ⟨47, true, (26147/250000)⟩, ⟨56, true, (6027/40000)⟩, ⟨146, true, (3098/15625)⟩, ⟨234, true, (324631/1000000)⟩, ⟨156, true, (248147/1000000)⟩, ⟨147, true, (5113/40000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (2891/15625)⟩, ⟨25, true, (853/4000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 19, 21, 22, 28, 32, 33, 35, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 63, 64, 67, 70, 71, 73, 74, 75, 77, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [40, 55, 61, 70, 67, 59, 44], ⟨457, true, (62247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [40, 20, 12, 21, 66, 5, 45], ⟨569, true, (2897/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [40, 52, 16, 22, 39, 35], ⟨16, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 53, 17, 23, 10, 55, 48], ⟨468, true, (28889/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 22, 67, 17, 69, 48, 47], ⟨579, true, (62287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [39, 1, 15, 16, 77, 21, 65], ⟨236, true, (62209/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [38, 1, 67, 72, 74, 14], ⟨37, true, (62759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 26, 64, 1, 28, 75, 74], ⟨56, true, (29049/125000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (29049/125000)⟩, ⟨37, true, (62759/500000)⟩, ⟨236, true, (62209/500000)⟩, ⟨579, true, (62287/500000)⟩, ⟨468, true, (28889/250000)⟩, ⟨16, false, (294981/500000)⟩, ⟨569, true, (2897/20000)⟩, ⟨457, true, (62247/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 27, 65, 2, 78, 1, 21], ⟨67, true, (49883/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [34, 50, 64, 65, 3, 12, 57], ⟨367, true, (70549/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [35, 51, 65, 66, 22, 27, 8], ⟨567, true, (162103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [34, 28, 14, 61, 83, 32, 82], ⟨26, true, (68579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [35, 29, 15, 62, 80, 12], ⟨36, true, (232571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [36, 30, 16, 63, 19, 14], ⟨236, true, (32509/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [37, 31, 17, 64, 68, 67], ⟨346, true, (11899/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [20, 57, 5, 64, 15, 79], ⟨17, true, (4127/40000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (4127/40000)⟩, ⟨346, true, (11899/100000)⟩, ⟨236, true, (32509/200000)⟩, ⟨36, true, (232571/1000000)⟩, ⟨26, true, (68579/500000)⟩, ⟨567, true, (162103/1000000)⟩, ⟨367, true, (70549/500000)⟩, ⟨67, true, (49883/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 58, 6, 65, 69, 31], ⟨147, true, (38751/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 59, 7, 66, 68, 34], ⟨157, true, (40917/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [23, 60, 8, 67, 22, 61, 16], ⟨579, true, (136351/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [41, 60, 28, 68, 91, 90, 88], ⟨27, true, (14813/125000)⟩⟩, ⟨.polynomial 38, [0, 81, 75], ⟨29, true, (38063/125000)⟩⟩, ⟨.polynomial 39, [8, 13, 71], ⟨35, true, (557963/1000000)⟩⟩, ⟨.polynomial 40, [88, 83, 3], ⟨59, true, (322351/1000000)⟩⟩, ⟨.polynomial 41, [7, 14, 65], ⟨16, true, (295941/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (295941/1000000)⟩, ⟨59, true, (322351/1000000)⟩, ⟨35, true, (557963/1000000)⟩, ⟨29, true, (38063/125000)⟩, ⟨27, true, (14813/125000)⟩, ⟨579, true, (136351/1000000)⟩, ⟨157, true, (40917/250000)⟩, ⟨147, true, (38751/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨16, true, (295941/1000000)⟩, ⟨59, true, (322351/1000000)⟩, ⟨35, true, (557963/1000000)⟩, ⟨29, true, (38063/125000)⟩, ⟨27, true, (14813/125000)⟩, ⟨579, true, (136351/1000000)⟩, ⟨157, true, (40917/250000)⟩, ⟨147, true, (38751/250000)⟩, ⟨346, true, (11899/100000)⟩, ⟨236, true, (32509/200000)⟩, ⟨26, true, (68579/500000)⟩, ⟨567, true, (162103/1000000)⟩, ⟨367, true, (70549/500000)⟩, ⟨56, true, (29049/125000)⟩, ⟨16, false, (294981/500000)⟩, ⟨569, true, (2897/20000)⟩, ⟨457, true, (62247/500000)⟩, ⟨13, true, (314923/1000000)⟩, ⟨123, true, (324631/1000000)⟩, ⟨139, true, (159219/500000)⟩, ⟨136, false, (133837/250000)⟩, ⟨256, true, (7097/50000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 21, 22, 23, 24, 25, 26, 29, 36, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 85, 86, 90, 91, 95, 96] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [9, 51, 8], ⟨234, true, (74907/200000)⟩⟩, ⟨.polynomial 43, [10, 22, 47], ⟨235, true, (79497/200000)⟩⟩, ⟨.polynomial 44, [48, 14, 13], ⟨357, true, (396201/1000000)⟩⟩, ⟨.polynomial 45, [49, 47, 18], ⟨359, true, (6617/20000)⟩⟩, ⟨.polynomial 46, [49, 16, 43], ⟨136, true, (163549/500000)⟩⟩, ⟨.polynomial 4, [64, 6, 8, 7, 38], ⟨25, true, (240467/1000000)⟩⟩, ⟨.polynomial 6, [8, 1, 23, 52, 29], ⟨36, true, (6041/25000)⟩⟩, ⟨.polynomial 47, [9, 52, 24, 4, 30], ⟨37, true, (50389/250000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (50389/250000)⟩, ⟨36, true, (6041/25000)⟩, ⟨25, true, (240467/1000000)⟩, ⟨136, true, (163549/500000)⟩, ⟨359, true, (6617/20000)⟩, ⟨357, true, (396201/1000000)⟩, ⟨235, true, (79497/200000)⟩, ⟨234, true, (74907/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [7, 3, 26, 16, 32], ⟨236, true, (183843/1000000)⟩⟩, ⟨.polynomial 49, [7, 54, 27, 6, 32], ⟨237, true, (188917/1000000)⟩⟩, ⟨.polynomial 7, [59, 5, 58, 56, 33], ⟨346, true, (119727/1000000)⟩⟩, ⟨.polynomial 50, [5, 7, 12, 9, 46], ⟨259, true, (236953/1000000)⟩⟩, ⟨.polynomial 51, [29, 51, 12, 57, 32], ⟨17, true, (53059/500000)⟩⟩, ⟨.polynomial 52, [31, 20, 65, 58, 37], ⟨127, true, (114793/1000000)⟩⟩, ⟨.polynomial 53, [62, 54, 33, 57, 37], ⟨149, true, (118507/1000000)⟩⟩, ⟨.polynomial 15, [10, 71, 54, 17, 60, 28, 47], ⟨367, true, (157461/1000000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (157461/1000000)⟩, ⟨149, true, (118507/1000000)⟩, ⟨127, true, (114793/1000000)⟩, ⟨17, true, (53059/500000)⟩, ⟨259, true, (236953/1000000)⟩, ⟨346, true, (119727/1000000)⟩, ⟨237, true, (188917/1000000)⟩, ⟨236, true, (183843/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [14, 71, 63, 19, 34, 17, 42], ⟨39, true, (428009/1000000)⟩⟩, ⟨.polynomial 55, [19, 67, 13, 21, 18, 7, 50], ⟨257, true, (91429/500000)⟩⟩, ⟨.polynomial 56, [68, 35, 72, 36, 21, 63, 40], ⟨27, true, (129451/1000000)⟩⟩, ⟨.polynomial 21, [76, 64, 35, 36, 75, 67, 42], ⟨47, true, (68397/500000)⟩⟩, ⟨.polynomial 57, [33, 65, 31, 37, 76, 15, 43], ⟨67, true, (117607/1000000)⟩⟩, ⟨.polynomial 22, [74, 16, 63, 39, 72, 68, 45], ⟨256, true, (86769/500000)⟩⟩, ⟨.polynomial 58, [0, 67, 33, 40, 4, 17, 45], ⟨267, true, (36673/250000)⟩⟩, ⟨.polynomial 59, [28, 41, 73, 70, 11, 68, 45], ⟨257, true, (96459/500000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (96459/500000)⟩, ⟨267, true, (36673/250000)⟩, ⟨256, true, (86769/500000)⟩, ⟨67, true, (117607/1000000)⟩, ⟨47, true, (68397/500000)⟩, ⟨27, true, (129451/1000000)⟩, ⟨257, true, (91429/500000)⟩, ⟨39, true, (428009/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [83, 66, 26, 75, 18, 13, 54], ⟨46, true, (118633/1000000)⟩⟩, ⟨.polynomial 60, [21, 0, 26, 14, 8, 67, 60], ⟨469, true, (67113/500000)⟩⟩, ⟨.polynomial 61, [24, 64, 73, 76, 44, 31, 52], ⟨379, true, (88389/500000)⟩⟩, ⟨.polynomial 62, [8, 81, 77], ⟨29, true, (315451/1000000)⟩⟩, ⟨.polynomial 63, [21, 41, 74], ⟨35, true, (70879/125000)⟩⟩, ⟨.polynomial 30, [85, 16, 35], ⟨15, true, (181393/500000)⟩⟩, ⟨.polynomial 64, [17, 9, 69], ⟨16, true, (12669/40000)⟩⟩, ⟨.polynomial 65, [22, 82, 20], ⟨234, true, (39657/100000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (39657/100000)⟩, ⟨16, true, (12669/40000)⟩, ⟨15, true, (181393/500000)⟩, ⟨35, true, (70879/125000)⟩, ⟨29, true, (315451/1000000)⟩, ⟨379, true, (88389/500000)⟩, ⟨469, true, (67113/500000)⟩, ⟨46, true, (118633/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [23, 10, 78], ⟨235, true, (450381/1000000)⟩⟩, ⟨.polynomial 66, [9, 19, 39], ⟨125, true, (471379/1000000)⟩⟩, ⟨.polynomial 67, [20, 11, 73], ⟨126, true, (70897/200000)⟩⟩, ⟨.polynomial 68, [21, 85, 73], ⟨129, true, (300793/1000000)⟩⟩, ⟨.polynomial 69, [25, 80, 10], ⟨349, true, (346953/1000000)⟩⟩, ⟨.polynomial 34, [82, 21, 76], ⟨136, true, (343461/1000000)⟩⟩, ⟨.polynomial 35, [83, 11, 76], ⟨139, true, (181389/500000)⟩⟩, ⟨.polynomial 36, [7], ⟨123, true, (39657/100000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (39657/100000)⟩, ⟨139, true, (181389/500000)⟩, ⟨136, true, (343461/1000000)⟩, ⟨349, true, (346953/1000000)⟩, ⟨129, true, (300793/1000000)⟩, ⟨126, true, (70897/200000)⟩, ⟨125, true, (471379/1000000)⟩, ⟨235, true, (450381/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [10], ⟨13, true, (181393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [77, 30, 16, 34, 42, 37, 82], ⟨569, true, (160377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 88, 55, 35, 1, 65], ⟨136, false, (512609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 49, 30, 99, 53, 21, 8], ⟨267, true, (173631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [58, 83, 23, 31, 45, 84, 2], ⟨579, true, (141273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 34, 96, 36, 39, 16, 102], ⟨56, true, (3769/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [77, 35, 97, 37, 27, 38, 26], ⟨67, true, (17707/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [78, 36, 98, 38, 13, 94, 90], ⟨156, true, (267001/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (267001/1000000)⟩, ⟨67, true, (17707/125000)⟩, ⟨56, true, (3769/15625)⟩, ⟨579, true, (141273/1000000)⟩, ⟨267, true, (173631/1000000)⟩, ⟨136, false, (512609/1000000)⟩, ⟨569, true, (160377/1000000)⟩, ⟨13, true, (181393/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨156, true, (267001/1000000)⟩, ⟨67, true, (17707/125000)⟩, ⟨56, true, (3769/15625)⟩, ⟨579, true, (141273/1000000)⟩, ⟨267, true, (173631/1000000)⟩, ⟨136, false, (512609/1000000)⟩, ⟨569, true, (160377/1000000)⟩, ⟨13, true, (181393/500000)⟩, ⟨123, true, (39657/100000)⟩, ⟨139, true, (181389/500000)⟩, ⟨136, true, (343461/1000000)⟩, ⟨349, true, (346953/1000000)⟩, ⟨129, true, (300793/1000000)⟩, ⟨126, true, (70897/200000)⟩, ⟨235, true, (450381/1000000)⟩, ⟨16, true, (12669/40000)⟩, ⟨35, true, (70879/125000)⟩, ⟨29, true, (315451/1000000)⟩, ⟨379, true, (88389/500000)⟩, ⟨469, true, (67113/500000)⟩, ⟨46, true, (118633/1000000)⟩, ⟨256, true, (86769/500000)⟩, ⟨47, true, (68397/500000)⟩, ⟨27, true, (129451/1000000)⟩, ⟨367, true, (157461/1000000)⟩, ⟨149, true, (118507/1000000)⟩, ⟨127, true, (114793/1000000)⟩, ⟨346, true, (119727/1000000)⟩, ⟨236, true, (183843/1000000)⟩, ⟨25, true, (240467/1000000)⟩, ⟨359, true, (6617/20000)⟩, ⟨157, true, (40917/250000)⟩, ⟨457, true, (62247/500000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 26, 28, 29, 32, 33, 34, 37, 39, 42, 44, 54, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [42, 27, 62, 28, 12, 9, 25], ⟨169, true, (37199/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [42, 58, 22, 29, 62, 19, 4], ⟨679, true, (124093/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [38, 51, 63, 28, 16, 60, 32], ⟨357, true, (105011/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [39, 52, 64, 29, 24, 3, 9], ⟨567, true, (11407/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [38, 4, 14, 61, 73, 33, 72], ⟨26, true, (75393/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [39, 5, 15, 62, 21, 12], ⟨36, true, (260689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [40, 6, 16, 63, 20, 14], ⟨236, true, (218563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [41, 7, 17, 64, 67, 66], ⟨346, true, (122033/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (122033/1000000)⟩, ⟨236, true, (218563/1000000)⟩, ⟨36, true, (260689/1000000)⟩, ⟨26, true, (75393/500000)⟩, ⟨567, true, (11407/62500)⟩, ⟨357, true, (105011/250000)⟩, ⟨679, true, (124093/1000000)⟩, ⟨169, true, (37199/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [42, 39, 64, 5, 24, 15], ⟨37, true, (234023/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 59, 33, 65, 16, 24], ⟨17, true, (1541/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [15, 60, 34, 66, 18, 23], ⟨127, true, (6813/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [16, 61, 35, 67, 44, 66], ⟨379, false, (20763/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [17, 62, 36, 68, 23, 37, 31], ⟨479, true, (40701/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 63, 37, 69, 43, 64, 19], ⟨579, true, (1187/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [19, 64, 38, 70, 23, 13], ⟨179, true, (99561/1000000)⟩⟩, ⟨.polynomial 70, [9, 35, 7], ⟨34, true, (100271/200000)⟩⟩]
def state15 : List Endpoint := [⟨34, true, (100271/200000)⟩, ⟨179, true, (99561/1000000)⟩, ⟨579, true, (1187/8000)⟩, ⟨479, true, (40701/250000)⟩, ⟨379, false, (20763/50000)⟩, ⟨127, true, (6813/50000)⟩, ⟨17, true, (1541/12500)⟩, ⟨37, true, (234023/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [10, 18, 73], ⟨35, true, (118981/200000)⟩⟩, ⟨.polynomial 71, [8, 82, 35], ⟨39, true, (503801/1000000)⟩⟩, ⟨.polynomial 72, [40, 83, 5], ⟨49, true, (196299/500000)⟩⟩, ⟨.polynomial 40, [85, 84, 5], ⟨59, true, (107/320)⟩⟩, ⟨.polynomial 41, [10, 21, 70], ⟨16, true, (22371/62500)⟩⟩, ⟨.polynomial 73, [22, 86, 19], ⟨69, true, (358749/1000000)⟩⟩, ⟨.polynomial 43, [15, 43, 79], ⟨235, true, (485101/1000000)⟩⟩, ⟨.polynomial 74, [12, 27, 73], ⟨126, true, (402891/1000000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (402891/1000000)⟩, ⟨235, true, (485101/1000000)⟩, ⟨69, true, (358749/1000000)⟩, ⟨16, true, (22371/62500)⟩, ⟨59, true, (107/320)⟩, ⟨49, true, (196299/500000)⟩, ⟨39, true, (503801/1000000)⟩, ⟨35, true, (118981/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [81, 34, 24], ⟨135, true, (351731/500000)⟩⟩, ⟨.polynomial 44, [82, 49, 21], ⟨357, true, (432973/1000000)⟩⟩, ⟨.polynomial 45, [83, 81, 32], ⟨359, true, (346377/1000000)⟩⟩, ⟨.polynomial 75, [83, 45, 12], ⟨139, true, (369339/1000000)⟩⟩, ⟨.polynomial 76, [97, 9, 45, 12, 72], ⟨24, true, (14637/62500)⟩⟩, ⟨.polynomial 4, [98, 9, 46, 12, 73], ⟨25, true, (13159/50000)⟩⟩, ⟨.polynomial 6, [13, 40, 37, 87, 64], ⟨36, true, (271611/1000000)⟩⟩, ⟨.polynomial 47, [14, 87, 38, 5, 65], ⟨37, true, (60583/250000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (60583/250000)⟩, ⟨36, true, (271611/1000000)⟩, ⟨25, true, (13159/50000)⟩, ⟨24, true, (14637/62500)⟩, ⟨139, true, (369339/1000000)⟩, ⟨359, true, (346377/1000000)⟩, ⟨357, true, (432973/1000000)⟩, ⟨135, true, (351731/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨37, true, (60583/250000)⟩, ⟨36, true, (271611/1000000)⟩, ⟨25, true, (13159/50000)⟩, ⟨24, true, (14637/62500)⟩, ⟨139, true, (369339/1000000)⟩, ⟨359, true, (346377/1000000)⟩, ⟨357, true, (432973/1000000)⟩, ⟨135, true, (351731/500000)⟩, ⟨126, true, (402891/1000000)⟩, ⟨235, true, (485101/1000000)⟩, ⟨69, true, (358749/1000000)⟩, ⟨16, true, (22371/62500)⟩, ⟨59, true, (107/320)⟩, ⟨49, true, (196299/500000)⟩, ⟨39, true, (503801/1000000)⟩, ⟨35, true, (118981/200000)⟩, ⟨579, true, (1187/8000)⟩, ⟨379, false, (20763/50000)⟩, ⟨346, true, (122033/1000000)⟩, ⟨26, true, (75393/500000)⟩, ⟨567, true, (11407/62500)⟩, ⟨169, true, (37199/200000)⟩, ⟨156, true, (267001/1000000)⟩, ⟨67, true, (17707/125000)⟩, ⟨56, true, (3769/15625)⟩, ⟨136, false, (512609/1000000)⟩, ⟨13, true, (181393/500000)⟩, ⟨123, true, (39657/100000)⟩, ⟨136, true, (343461/1000000)⟩, ⟨29, true, (315451/1000000)⟩, ⟨256, true, (86769/500000)⟩, ⟨27, true, (129451/1000000)⟩, ⟨457, true, (62247/500000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨245, true, (1105029627/6300100000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 24, 27, 28, 31, 32, 33, 34, 37, 39, 40, 42, 49, 53, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 77, [9, 28, 27, 56, 34], ⟨236, true, (29021/125000)⟩⟩, ⟨.polynomial 49, [10, 56, 28, 7, 35], ⟨237, true, (24737/100000)⟩⟩, ⟨.polynomial 78, [11, 6, 29, 7, 36], ⟨239, true, (361131/1000000)⟩⟩, ⟨.polynomial 50, [5, 8, 15, 12, 49], ⟨259, true, (144533/500000)⟩⟩, ⟨.polynomial 51, [30, 53, 15, 59, 29], ⟨17, true, (32689/250000)⟩⟩, ⟨.polynomial 79, [32, 54, 13, 60, 30], ⟨127, true, (72521/500000)⟩⟩, ⟨.polynomial 53, [63, 56, 10, 59, 40], ⟨149, true, (125679/1000000)⟩⟩, ⟨.polynomial 80, [14, 56, 62, 29, 32], ⟨157, true, (88033/500000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (88033/500000)⟩, ⟨149, true, (125679/1000000)⟩, ⟨127, true, (72521/500000)⟩, ⟨17, true, (32689/250000)⟩, ⟨259, true, (144533/500000)⟩, ⟨239, true, (361131/1000000)⟩, ⟨237, true, (24737/100000)⟩, ⟨236, true, (29021/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 81, [63, 29, 12, 57, 33], ⟨179, true, (100751/1000000)⟩⟩, ⟨.polynomial 82, [59, 8, 13, 39, 14, 17, 43], ⟨269, true, (16061/62500)⟩⟩, ⟨.polynomial 55, [25, 69, 15, 41, 22, 8, 54], ⟨257, true, (110007/500000)⟩⟩, ⟨.polynomial 83, [39, 70, 60, 8, 66, 1, 47], ⟨367, true, (177687/1000000)⟩⟩, ⟨.polynomial 18, [15, 68, 72, 27, 31, 70, 53], ⟨46, true, (31783/250000)⟩⟩, ⟨.polynomial 84, [0, 18, 23, 71, 26, 69, 59], ⟨469, true, (8903/62500)⟩⟩, ⟨.polynomial 19, [75, 70, 22, 72, 74, 21, 55], ⟨146, true, (219761/1000000)⟩⟩, ⟨.polynomial 56, [74, 41, 78, 42, 44, 70, 48], ⟨27, true, (7369/50000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (7369/50000)⟩, ⟨146, true, (219761/1000000)⟩, ⟨469, true, (8903/62500)⟩, ⟨46, true, (31783/250000)⟩, ⟨367, true, (177687/1000000)⟩, ⟨257, true, (110007/500000)⟩, ⟨269, true, (16061/62500)⟩, ⟨179, true, (100751/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [81, 71, 48, 42, 80, 73, 50], ⟨47, true, (17949/125000)⟩⟩, ⟨.polynomial 22, [79, 45, 69, 44, 77, 24, 52], ⟨256, true, (185449/1000000)⟩⟩, ⟨.polynomial 58, [0, 73, 38, 45, 7, 46, 52], ⟨267, true, (47117/250000)⟩⟩, ⟨.polynomial 59, [35, 46, 78, 26, 15, 74, 52], ⟨257, true, (44571/200000)⟩⟩, ⟨.polynomial 85, [87, 6, 34, 80, 49, 38, 59], ⟨46, true, (6547/50000)⟩⟩, ⟨.polynomial 60, [26, 0, 33, 39, 35, 73, 67], ⟨469, true, (30351/200000)⟩⟩, ⟨.polynomial 27, [89, 38, 31, 85, 37, 81, 39], ⟨25, true, (275103/1000000)⟩⟩, ⟨.polynomial 61, [32, 14, 30, 82, 50, 39, 60], ⟨379, true, (41993/200000)⟩⟩]
def state20 : List Endpoint := [⟨379, true, (41993/200000)⟩, ⟨25, true, (275103/1000000)⟩, ⟨469, true, (30351/200000)⟩, ⟨46, true, (6547/50000)⟩, ⟨257, true, (44571/200000)⟩, ⟨267, true, (47117/250000)⟩, ⟨256, true, (185449/1000000)⟩, ⟨47, true, (17949/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [8, 87, 83], ⟨29, true, (16669/50000)⟩⟩, ⟨.polynomial 63, [26, 49, 81], ⟨35, true, (605827/1000000)⟩⟩, ⟨.polynomial 30, [90, 21, 18], ⟨15, true, (199911/500000)⟩⟩, ⟨.polynomial 64, [22, 50, 76], ⟨16, true, (91353/250000)⟩⟩, ⟨.polynomial 65, [27, 88, 46], ⟨234, true, (447201/1000000)⟩⟩, ⟨.polynomial 31, [28, 11, 85], ⟨235, true, (510617/1000000)⟩⟩, ⟨.polynomial 66, [10, 24, 22], ⟨125, true, (543963/1000000)⟩⟩, ⟨.polynomial 67, [25, 12, 80], ⟨126, true, (42651/100000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (42651/100000)⟩, ⟨125, true, (543963/1000000)⟩, ⟨235, true, (510617/1000000)⟩, ⟨234, true, (447201/1000000)⟩, ⟨16, true, (91353/250000)⟩, ⟨15, true, (199911/500000)⟩, ⟨35, true, (605827/1000000)⟩, ⟨29, true, (16669/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨126, true, (42651/100000)⟩, ⟨125, true, (543963/1000000)⟩, ⟨235, true, (510617/1000000)⟩, ⟨234, true, (447201/1000000)⟩, ⟨16, true, (91353/250000)⟩, ⟨15, true, (199911/500000)⟩, ⟨35, true, (605827/1000000)⟩, ⟨29, true, (16669/50000)⟩, ⟨379, true, (41993/200000)⟩, ⟨25, true, (275103/1000000)⟩, ⟨469, true, (30351/200000)⟩, ⟨46, true, (6547/50000)⟩, ⟨257, true, (44571/200000)⟩, ⟨256, true, (185449/1000000)⟩, ⟨47, true, (17949/125000)⟩, ⟨27, true, (7369/50000)⟩, ⟨146, true, (219761/1000000)⟩, ⟨367, true, (177687/1000000)⟩, ⟨179, true, (100751/1000000)⟩, ⟨157, true, (88033/500000)⟩, ⟨149, true, (125679/1000000)⟩, ⟨127, true, (72521/500000)⟩, ⟨17, true, (32689/250000)⟩, ⟨236, true, (29021/125000)⟩, ⟨37, true, (60583/250000)⟩, ⟨36, true, (271611/1000000)⟩, ⟨359, true, (346377/1000000)⟩, ⟨135, true, (351731/500000)⟩, ⟨59, true, (107/320)⟩, ⟨579, true, (1187/8000)⟩, ⟨346, true, (122033/1000000)⟩, ⟨26, true, (75393/500000)⟩, ⟨567, true, (11407/62500)⟩, ⟨457, true, (62247/500000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27, 31, 32, 33, 37, 39, 44, 48, 50, 51, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [21, 60, 18], ⟨129, true, (338793/1000000)⟩⟩, ⟨.polynomial 69, [31, 56, 11], ⟨349, true, (91697/250000)⟩⟩, ⟨.polynomial 86, [59, 19, 34], ⟨357, true, (453199/1000000)⟩⟩, ⟨.polynomial 34, [59, 20, 53], ⟨136, true, (363687/1000000)⟩⟩, ⟨.polynomial 35, [60, 12, 22], ⟨139, true, (100929/250000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (447201/1000000)⟩⟩, ⟨.polynomial 37, [11], ⟨13, true, (199911/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [55, 37, 18, 32, 35, 33, 59], ⟨569, true, (42199/250000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (42199/250000)⟩, ⟨13, true, (199911/500000)⟩, ⟨123, true, (447201/1000000)⟩, ⟨139, true, (100929/250000)⟩, ⟨136, true, (363687/1000000)⟩, ⟨357, true, (453199/1000000)⟩, ⟨349, true, (91697/250000)⟩, ⟨129, true, (338793/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 27, 30, 71, 39, 21, 8], ⟨267, true, (98253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [52, 39, 70, 32, 18, 15, 73], ⟨56, true, (6333/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 40, 71, 33, 25, 34, 24], ⟨67, true, (31641/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 41, 72, 34, 12, 38, 65], ⟨156, true, (282971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [55, 42, 73, 35, 11, 7, 32], ⟨169, true, (102131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [55, 70, 26, 36, 7, 48], ⟨136, false, (497141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 7,9, true⟩, [56, 71, 27, 37, 74, 22, 43], ⟨679, true, (434/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [52, 33, 75, 36, 28, 3, 7], ⟨567, true, (48307/250000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (48307/250000)⟩, ⟨679, true, (434/3125)⟩, ⟨136, false, (497141/1000000)⟩, ⟨169, true, (102131/500000)⟩, ⟨156, true, (282971/1000000)⟩, ⟨67, true, (31641/200000)⟩, ⟨56, true, (6333/25000)⟩, ⟨267, true, (98253/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [51, 4, 12, 73, 82, 25, 81], ⟨26, true, (2107/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 5, 13, 74, 23, 10], ⟨36, true, (293801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [53, 6, 14, 75, 65, 23], ⟨56, false, (75477/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [54, 7, 15, 76, 21, 13], ⟨236, true, (129661/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,5, false⟩, [55, 8, 16, 77, 62, 21], ⟨256, false, (37867/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [56, 9, 17, 78, 80, 79], ⟨346, true, (124883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [57, 10, 18, 79, 57], ⟨356, false, (229837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [58, 11, 19, 80, 59, 77], ⟨146, false, (368561/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (368561/1000000)⟩, ⟨356, false, (229837/1000000)⟩, ⟨346, true, (124883/1000000)⟩, ⟨256, false, (37867/125000)⟩, ⟨236, true, (129661/500000)⟩, ⟨56, false, (75477/200000)⟩, ⟨36, true, (293801/1000000)⟩, ⟨26, true, (2107/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [59, 12, 20, 81, 59], ⟨156, false, (13119/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [60, 44, 81, 22, 31, 18], ⟨37, true, (67753/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 76, 43, 82, 19, 30], ⟨17, true, (8947/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [13, 77, 44, 83, 29, 65, 40], ⟨257, false, (385873/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 78, 45, 84, 22, 28], ⟨127, true, (40861/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [15, 79, 46, 85, 64, 6], ⟨357, false, (591559/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [16, 80, 47, 86, 64, 85], ⟨379, false, (203539/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [17, 81, 48, 87, 29, 51, 41], ⟨479, true, (175661/1000000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (175661/1000000)⟩, ⟨379, false, (203539/500000)⟩, ⟨357, false, (591559/1000000)⟩, ⟨127, true, (40861/250000)⟩, ⟨257, false, (385873/1000000)⟩, ⟨17, true, (8947/62500)⟩, ⟨37, true, (67753/250000)⟩, ⟨156, false, (13119/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 82, 49, 88, 59, 20], ⟨157, true, (184531/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [19, 83, 50, 89, 59, 84, 25], ⟨579, true, (77289/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [20, 84, 51, 90, 29, 21], ⟨179, true, (56867/500000)⟩⟩, ⟨.polynomial 70, [17, 46, 13], ⟨34, true, (68703/125000)⟩⟩, ⟨.polynomial 39, [18, 26, 93], ⟨35, true, (640121/1000000)⟩⟩, ⟨.polynomial 71, [11, 99, 45], ⟨39, true, (573977/1000000)⟩⟩, ⟨.polynomial 72, [52, 100, 6], ⟨49, true, (412253/1000000)⟩⟩, ⟨.polynomial 40, [102, 101, 5], ⟨59, true, (170289/500000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (170289/500000)⟩, ⟨49, true, (412253/1000000)⟩, ⟨39, true, (573977/1000000)⟩, ⟨35, true, (640121/1000000)⟩, ⟨34, true, (68703/125000)⟩, ⟨179, true, (56867/500000)⟩, ⟨579, true, (77289/500000)⟩, ⟨157, true, (184531/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨59, true, (170289/500000)⟩, ⟨49, true, (412253/1000000)⟩, ⟨39, true, (573977/1000000)⟩, ⟨35, true, (640121/1000000)⟩, ⟨34, true, (68703/125000)⟩, ⟨179, true, (56867/500000)⟩, ⟨579, true, (77289/500000)⟩, ⟨157, true, (184531/1000000)⟩, ⟨379, false, (203539/500000)⟩, ⟨357, false, (591559/1000000)⟩, ⟨127, true, (40861/250000)⟩, ⟨257, false, (385873/1000000)⟩, ⟨17, true, (8947/62500)⟩, ⟨156, false, (13119/31250)⟩, ⟨146, false, (368561/1000000)⟩, ⟨346, true, (124883/1000000)⟩, ⟨256, false, (37867/125000)⟩, ⟨236, true, (129661/500000)⟩, ⟨56, false, (75477/200000)⟩, ⟨26, true, (2107/12500)⟩, ⟨567, true, (48307/250000)⟩, ⟨679, true, (434/3125)⟩, ⟨136, false, (497141/1000000)⟩, ⟨169, true, (102131/500000)⟩, ⟨156, true, (282971/1000000)⟩, ⟨67, true, (31641/200000)⟩, ⟨56, true, (6333/25000)⟩, ⟨267, true, (98253/500000)⟩, ⟨569, true, (42199/250000)⟩, ⟨13, true, (199911/500000)⟩, ⟨123, true, (447201/1000000)⟩, ⟨136, true, (363687/1000000)⟩, ⟨29, true, (16669/50000)⟩, ⟨379, true, (41993/200000)⟩, ⟨469, true, (30351/200000)⟩, ⟨257, true, (44571/200000)⟩, ⟨256, true, (185449/1000000)⟩, ⟨27, true, (7369/50000)⟩, ⟨146, true, (219761/1000000)⟩, ⟨367, true, (177687/1000000)⟩, ⟨457, true, (62247/500000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 47, 48, 50, 52, 53, 55, 56, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [12, 25, 56], ⟨16, true, (394357/1000000)⟩⟩, ⟨.polynomial 73, [26, 68, 22], ⟨69, true, (78017/200000)⟩⟩, ⟨.polynomial 43, [19, 38, 65], ⟨235, true, (537771/1000000)⟩⟩, ⟨.polynomial 87, [38, 13, 10], ⟨125, true, (57083/100000)⟩⟩, ⟨.polynomial 74, [14, 31, 60], ⟨126, true, (9059/20000)⟩⟩, ⟨.polynomial 88, [15, 70, 10], ⟨129, true, (185089/500000)⟩⟩, ⟨.polynomial 0, [21, 37, 44], ⟨134, true, (708331/1000000)⟩⟩, ⟨.polynomial 89, [22, 68, 41], ⟨349, true, (184819/500000)⟩⟩]
def state27 : List Endpoint := [⟨349, true, (184819/500000)⟩, ⟨134, true, (708331/1000000)⟩, ⟨129, true, (185089/500000)⟩, ⟨126, true, (9059/20000)⟩, ⟨125, true, (57083/100000)⟩, ⟨235, true, (537771/1000000)⟩, ⟨69, true, (78017/200000)⟩, ⟨16, true, (394357/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 1, [71, 39, 32], ⟨135, true, (369829/500000)⟩⟩, ⟨.polynomial 44, [72, 48, 29], ⟨357, true, (92783/200000)⟩⟩, ⟨.polynomial 44, [19, 73, 30], ⟨367, false, (305331/1000000)⟩⟩, ⟨.polynomial 45, [74, 72, 39], ⟨359, true, (88699/250000)⟩⟩, ⟨.polynomial 75, [74, 45, 17], ⟨139, true, (416699/1000000)⟩⟩, ⟨.polynomial 76, [83, 14, 45, 17, 64], ⟨24, true, (53313/200000)⟩⟩, ⟨.polynomial 4, [84, 14, 46, 17, 65], ⟨25, true, (294841/1000000)⟩⟩, ⟨.polynomial 6, [18, 46, 44, 78, 57], ⟨36, true, (30803/100000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (30803/100000)⟩, ⟨25, true, (294841/1000000)⟩, ⟨24, true, (53313/200000)⟩, ⟨139, true, (416699/1000000)⟩, ⟨359, true, (88699/250000)⟩, ⟨367, false, (305331/1000000)⟩, ⟨357, true, (92783/200000)⟩, ⟨135, true, (369829/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [13, 47, 46, 79, 58], ⟨236, true, (270589/1000000)⟩⟩, ⟨.polynomial 49, [14, 79, 47, 7, 59], ⟨237, true, (73439/250000)⟩⟩, ⟨.polynomial 78, [15, 5, 48, 6, 60], ⟨239, true, (436687/1000000)⟩⟩, ⟨.polynomial 50, [4, 7, 19, 16, 72], ⟨259, true, (328309/1000000)⟩⟩, ⟨.polynomial 90, [16, 79, 56, 80, 33], ⟨245, true, (90507/500000)⟩⟩, ⟨.polynomial 51, [50, 77, 20, 83, 43], ⟨17, true, (74283/500000)⟩⟩, ⟨.polynomial 79, [52, 78, 17, 84, 44], ⟨127, true, (16839/100000)⟩⟩, ⟨.polynomial 81, [85, 46, 10, 79, 45], ⟨179, true, (58081/500000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (58081/500000)⟩, ⟨127, true, (16839/100000)⟩, ⟨17, true, (74283/500000)⟩, ⟨245, true, (90507/500000)⟩, ⟨259, true, (328309/1000000)⟩, ⟨239, true, (436687/1000000)⟩, ⟨237, true, (73439/250000)⟩, ⟨236, true, (270589/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [90, 48, 19, 83, 38], ⟨256, true, (5803/31250)⟩⟩, ⟨.polynomial 91, [91, 49, 20, 84, 41], ⟨146, true, (56481/250000)⟩⟩, ⟨.polynomial 92, [89, 0, 57, 85, 39], ⟨346, true, (16327/125000)⟩⟩, ⟨.polynomial 93, [17, 83, 89, 47, 16], ⟨157, true, (200157/1000000)⟩⟩, ⟨.polynomial 82, [85, 11, 15, 3, 16, 23, 70], ⟨269, true, (300343/1000000)⟩⟩, ⟨.polynomial 94, [33, 94, 21, 66, 30, 11, 80], ⟨247, true, (10909/40000)⟩⟩, ⟨.polynomial 55, [33, 95, 18, 67, 30, 12, 81], ⟨257, true, (254889/1000000)⟩⟩, ⟨.polynomial 95, [91, 96, 88, 1, 89, 8, 42], ⟨149, true, (1701/12500)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (1701/12500)⟩, ⟨257, true, (254889/1000000)⟩, ⟨247, true, (10909/40000)⟩, ⟨269, true, (300343/1000000)⟩, ⟨157, true, (200157/1000000)⟩, ⟨346, true, (16327/125000)⟩, ⟨146, true, (56481/250000)⟩, ⟨256, true, (5803/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨149, true, (1701/12500)⟩, ⟨257, true, (254889/1000000)⟩, ⟨269, true, (300343/1000000)⟩, ⟨157, true, (200157/1000000)⟩, ⟨346, true, (16327/125000)⟩, ⟨179, true, (58081/500000)⟩, ⟨127, true, (16839/100000)⟩, ⟨17, true, (74283/500000)⟩, ⟨245, true, (90507/500000)⟩, ⟨259, true, (328309/1000000)⟩, ⟨239, true, (436687/1000000)⟩, ⟨236, true, (270589/1000000)⟩, ⟨36, true, (30803/100000)⟩, ⟨24, true, (53313/200000)⟩, ⟨359, true, (88699/250000)⟩, ⟨357, true, (92783/200000)⟩, ⟨135, true, (369829/500000)⟩, ⟨134, true, (708331/1000000)⟩, ⟨129, true, (185089/500000)⟩, ⟨125, true, (57083/100000)⟩, ⟨235, true, (537771/1000000)⟩, ⟨69, true, (78017/200000)⟩, ⟨59, true, (170289/500000)⟩, ⟨49, true, (412253/1000000)⟩, ⟨39, true, (573977/1000000)⟩, ⟨35, true, (640121/1000000)⟩, ⟨579, true, (77289/500000)⟩, ⟨379, false, (203539/500000)⟩, ⟨257, false, (385873/1000000)⟩, ⟨156, false, (13119/31250)⟩, ⟨56, false, (75477/200000)⟩, ⟨26, true, (2107/12500)⟩, ⟨567, true, (48307/250000)⟩, ⟨67, true, (31641/200000)⟩, ⟨56, true, (6333/25000)⟩, ⟨569, true, (42199/250000)⟩, ⟨13, true, (199911/500000)⟩, ⟨123, true, (447201/1000000)⟩, ⟨136, true, (363687/1000000)⟩, ⟨29, true, (16669/50000)⟩, ⟨457, true, (62247/500000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 23, 25, 26, 28, 29, 30, 32, 33, 34, 35, 38, 40, 43, 45, 50, 51, 52, 57, 58, 60, 61, 62, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 83, [38, 65, 56, 10, 62, 2, 44], ⟨367, true, (203401/1000000)⟩⟩, ⟨.polynomial 18, [14, 64, 67, 26, 32, 65, 50], ⟨46, true, (13963/100000)⟩⟩, ⟨.polynomial 84, [0, 16, 23, 66, 25, 65, 55], ⟨469, true, (155229/1000000)⟩⟩, ⟨.polynomial 56, [68, 39, 70, 40, 42, 65, 44], ⟨27, true, (161859/1000000)⟩⟩, ⟨.polynomial 22, [12, 42, 63, 41, 70, 20, 47], ⟨256, true, (201039/1000000)⟩⟩, ⟨.polynomial 96, [13, 67, 45, 42, 6, 22, 47], ⟨247, true, (288711/1000000)⟩⟩, ⟨.polynomial 58, [1, 68, 38, 43, 7, 44, 48], ⟨267, true, (225681/1000000)⟩⟩, ⟨.polynomial 59, [33, 44, 72, 23, 16, 69, 35], ⟨139, true, (218269/500000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (218269/500000)⟩, ⟨267, true, (225681/1000000)⟩, ⟨247, true, (288711/1000000)⟩, ⟨256, true, (201039/1000000)⟩, ⟨27, true, (161859/1000000)⟩, ⟨469, true, (155229/1000000)⟩, ⟨46, true, (13963/100000)⟩, ⟨367, true, (203401/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 85, [78, 5, 32, 74, 47, 12, 55], ⟨46, true, (36973/250000)⟩⟩, ⟨.polynomial 60, [23, 0, 31, 13, 33, 68, 62], ⟨469, true, (536/3125)⟩⟩, ⟨.polynomial 97, [26, 76, 29, 14, 47, 69, 59], ⟨146, true, (61401/250000)⟩⟩, ⟨.polynomial 98, [24, 46, 34, 6, 50, 70, 41], ⟨249, true, (210499/500000)⟩⟩, ⟨.polynomial 99, [49, 47, 4, 7, 30, 75, 41], ⟨239, true, (235433/500000)⟩⟩, ⟨.polynomial 100, [83, 39, 0, 81, 52, 28, 64], ⟨257, true, (128021/500000)⟩⟩, ⟨.polynomial 27, [84, 40, 34, 81, 39, 79, 41], ⟨25, true, (76103/250000)⟩⟩, ⟨.polynomial 62, [11, 82, 80], ⟨29, true, (347859/1000000)⟩⟩]
def state32 : List Endpoint := [⟨29, true, (347859/1000000)⟩, ⟨25, true, (76103/250000)⟩, ⟨257, true, (128021/500000)⟩, ⟨239, true, (235433/500000)⟩, ⟨249, true, (210499/500000)⟩, ⟨146, true, (61401/250000)⟩, ⟨469, true, (536/3125)⟩, ⟨46, true, (36973/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [28, 50, 79], ⟨35, true, (13087/20000)⟩⟩, ⟨.polynomial 30, [85, 24, 20], ⟨15, true, (441723/1000000)⟩⟩, ⟨.polynomial 64, [25, 51, 74], ⟨16, true, (399771/1000000)⟩⟩, ⟨.polynomial 65, [30, 85, 23], ⟨234, true, (98841/200000)⟩⟩, ⟨.polynomial 31, [31, 15, 83], ⟨235, true, (141157/250000)⟩⟩, ⟨.polynomial 66, [7, 27, 24], ⟨125, true, (624589/1000000)⟩⟩, ⟨.polynomial 67, [28, 15, 78], ⟨126, true, (487071/1000000)⟩⟩, ⟨.polynomial 101, [27, 61, 12], ⟨134, true, (739907/1000000)⟩⟩]
def state33 : List Endpoint := [⟨134, true, (739907/1000000)⟩, ⟨126, true, (487071/1000000)⟩, ⟨125, true, (624589/1000000)⟩, ⟨235, true, (141157/250000)⟩, ⟨234, true, (98841/200000)⟩, ⟨16, true, (399771/1000000)⟩, ⟨15, true, (441723/1000000)⟩, ⟨35, true, (13087/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨134, true, (739907/1000000)⟩, ⟨126, true, (487071/1000000)⟩, ⟨125, true, (624589/1000000)⟩, ⟨235, true, (141157/250000)⟩, ⟨234, true, (98841/200000)⟩, ⟨16, true, (399771/1000000)⟩, ⟨15, true, (441723/1000000)⟩, ⟨35, true, (13087/20000)⟩, ⟨29, true, (347859/1000000)⟩, ⟨25, true, (76103/250000)⟩, ⟨257, true, (128021/500000)⟩, ⟨249, true, (210499/500000)⟩, ⟨146, true, (61401/250000)⟩, ⟨469, true, (536/3125)⟩, ⟨46, true, (36973/250000)⟩, ⟨267, true, (225681/1000000)⟩, ⟨247, true, (288711/1000000)⟩, ⟨256, true, (201039/1000000)⟩, ⟨27, true, (161859/1000000)⟩, ⟨367, true, (203401/1000000)⟩, ⟨149, true, (1701/12500)⟩, ⟨157, true, (200157/1000000)⟩, ⟨346, true, (16327/125000)⟩, ⟨179, true, (58081/500000)⟩, ⟨127, true, (16839/100000)⟩, ⟨245, true, (90507/500000)⟩, ⟨259, true, (328309/1000000)⟩, ⟨236, true, (270589/1000000)⟩, ⟨36, true, (30803/100000)⟩, ⟨359, true, (88699/250000)⟩, ⟨357, true, (92783/200000)⟩, ⟨59, true, (170289/500000)⟩, ⟨567, true, (48307/250000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 46, 56, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [22, 52, 13], ⟨349, true, (6174/15625)⟩⟩, ⟨.polynomial 102, [31, 54, 22], ⟨135, true, (47317/62500)⟩⟩, ⟨.polynomial 102, [36, 55, 23], ⟨357, false, (291669/500000)⟩⟩, ⟨.polynomial 86, [57, 22, 35], ⟨357, true, (489629/1000000)⟩⟩, ⟨.polynomial 34, [57, 23, 51], ⟨136, true, (389401/1000000)⟩⟩, ⟨.polynomial 36, [9], ⟨123, true, (98841/200000)⟩⟩, ⟨.polynomial 37, [12], ⟨13, true, (441723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 63, 65, 25, 67, 32, 56], ⟨457, true, (125579/1000000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (125579/1000000)⟩, ⟨13, true, (441723/1000000)⟩, ⟨123, true, (98841/200000)⟩, ⟨136, true, (389401/1000000)⟩, ⟨357, true, (489629/1000000)⟩, ⟨357, false, (291669/500000)⟩, ⟨135, true, (47317/62500)⟩, ⟨349, true, (6174/15625)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [53, 30, 22, 36, 39, 37, 57], ⟨569, true, (44747/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 31, 66, 36, 18, 16, 69], ⟨56, true, (267277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [51, 32, 67, 37, 49, 48], ⟨126, false, (672523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 33, 68, 38, 13, 9, 62], ⟨156, true, (6239/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,1, false⟩, [52, 66, 29, 39, 6, 46], ⟨136, false, (473189/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [2, 60, 28, 37, 7, 0], ⟨137, false, (180623/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [50, 37, 70, 38, 18, 14, 13], ⟨347, true, (30107/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [51, 38, 71, 39, 32, 3, 6], ⟨567, true, (208647/1000000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (208647/1000000)⟩, ⟨347, true, (30107/62500)⟩, ⟨137, false, (180623/1000000)⟩, ⟨136, false, (473189/1000000)⟩, ⟨156, true, (6239/20000)⟩, ⟨126, false, (672523/1000000)⟩, ⟨56, true, (267277/1000000)⟩, ⟨569, true, (44747/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 4, 11, 70, 23, 9], ⟨36, true, (337577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [51, 5, 12, 71, 61, 23], ⟨56, false, (13889/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [52, 6, 13, 72, 21, 12], ⟨236, true, (60657/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [53, 7, 14, 73, 74, 19], ⟨346, true, (133377/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 8, 15, 74, 55, 71], ⟨146, false, (339223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [55, 9, 16, 75, 55], ⟨156, false, (197047/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,5, true⟩, [19, 6, 41, 76, 19], ⟨356, false, (17129/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [20, 7, 42, 77, 57, 9], ⟨136, false, (452051/1000000)⟩⟩]
def state36 : List Endpoint := [⟨136, false, (452051/1000000)⟩, ⟨356, false, (17129/100000)⟩, ⟨156, false, (197047/500000)⟩, ⟨146, false, (339223/1000000)⟩, ⟨346, true, (133377/1000000)⟩, ⟨236, true, (60657/200000)⟩, ⟨56, false, (13889/40000)⟩, ⟨36, true, (337577/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [0, 71, 43, 77, 17, 29], ⟨17, true, (173119/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [1, 72, 44, 78, 29, 63, 82], ⟨247, false, (395049/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [2, 73, 45, 79, 29, 63, 43], ⟨257, false, (327793/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [3, 74, 46, 80, 21, 28], ⟨127, true, (50469/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [4, 75, 47, 81, 62, 5], ⟨357, false, (551093/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [5, 76, 48, 82, 62, 81], ⟨379, false, (5938/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 77, 49, 83, 30, 42], ⟨147, true, (50687/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,6, false⟩, [7, 78, 50, 84, 11, 10], ⟨467, false, (10763/62500)⟩⟩]
def state37 : List Endpoint := [⟨467, false, (10763/62500)⟩, ⟨147, true, (50687/250000)⟩, ⟨379, false, (5938/15625)⟩, ⟨357, false, (551093/1000000)⟩, ⟨127, true, (50469/250000)⟩, ⟨257, false, (327793/1000000)⟩, ⟨247, false, (395049/1000000)⟩, ⟨17, true, (173119/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨467, false, (10763/62500)⟩, ⟨147, true, (50687/250000)⟩, ⟨379, false, (5938/15625)⟩, ⟨357, false, (551093/1000000)⟩, ⟨127, true, (50469/250000)⟩, ⟨257, false, (327793/1000000)⟩, ⟨247, false, (395049/1000000)⟩, ⟨17, true, (173119/1000000)⟩, ⟨136, false, (452051/1000000)⟩, ⟨156, false, (197047/500000)⟩, ⟨146, false, (339223/1000000)⟩, ⟨346, true, (133377/1000000)⟩, ⟨236, true, (60657/200000)⟩, ⟨56, false, (13889/40000)⟩, ⟨36, true, (337577/1000000)⟩, ⟨567, true, (208647/1000000)⟩, ⟨347, true, (30107/62500)⟩, ⟨156, true, (6239/20000)⟩, ⟨56, true, (267277/1000000)⟩, ⟨569, true, (44747/250000)⟩, ⟨457, true, (125579/1000000)⟩, ⟨123, true, (98841/200000)⟩, ⟨136, true, (389401/1000000)⟩, ⟨357, true, (489629/1000000)⟩, ⟨135, true, (47317/62500)⟩, ⟨29, true, (347859/1000000)⟩, ⟨257, true, (128021/500000)⟩, ⟨249, true, (210499/500000)⟩, ⟨267, true, (225681/1000000)⟩, ⟨247, true, (288711/1000000)⟩, ⟨256, true, (201039/1000000)⟩, ⟨27, true, (161859/1000000)⟩, ⟨367, true, (203401/1000000)⟩, ⟨149, true, (1701/12500)⟩, ⟨259, true, (328309/1000000)⟩, ⟨359, true, (88699/250000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 26, 27, 28, 30, 40, 42, 43, 47, 48, 49, 50, 51, 52, 58, 61, 66, 68, 69, 70, 72, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 44, 32, 50, 24, 17], ⟨157, true, (27491/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,6, false⟩, [9, 45, 33, 51, 52, 10], ⟨567, false, (212809/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 46, 34, 52, 37, 47, 21], ⟨579, true, (164549/1000000)⟩⟩, ⟨.polynomial 39, [17, 21, 54], ⟨35, true, (348927/500000)⟩⟩, ⟨.polynomial 103, [60, 11, 3], ⟨15, true, (486047/1000000)⟩⟩, ⟨.polynomial 40, [61, 60, 2], ⟨59, true, (350549/1000000)⟩⟩, ⟨.polynomial 42, [18, 60, 17], ⟨234, true, (264831/500000)⟩⟩, ⟨.polynomial 43, [19, 37, 58], ⟨235, true, (149331/250000)⟩⟩]
def state38 : List Endpoint := [⟨235, true, (149331/250000)⟩, ⟨234, true, (264831/500000)⟩, ⟨59, true, (350549/1000000)⟩, ⟨15, true, (486047/1000000)⟩, ⟨35, true, (348927/500000)⟩, ⟨579, true, (164549/1000000)⟩, ⟨567, false, (212809/1000000)⟩, ⟨157, true, (27491/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 104, [37, 12, 9], ⟨124, true, (138667/200000)⟩⟩, ⟨.polynomial 87, [35, 13, 8], ⟨125, true, (338923/500000)⟩⟩, ⟨.polynomial 74, [14, 38, 54], ⟨126, true, (520557/1000000)⟩⟩, ⟨.polynomial 88, [48, 15, 64], ⟨179, false, (521/2500)⟩⟩, ⟨.polynomial 105, [28, 62, 13], ⟨134, true, (38873/50000)⟩⟩, ⟨.polynomial 2, [36, 63, 12], ⟨135, true, (802557/1000000)⟩⟩, ⟨.polynomial 44, [65, 46, 29], ⟨357, true, (63131/125000)⟩⟩, ⟨.polynomial 44, [18, 66, 30], ⟨367, false, (124723/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, false, (124723/500000)⟩, ⟨357, true, (63131/125000)⟩, ⟨135, true, (802557/1000000)⟩, ⟨134, true, (38873/50000)⟩, ⟨179, false, (521/2500)⟩, ⟨126, true, (520557/1000000)⟩, ⟨125, true, (338923/500000)⟩, ⟨124, true, (138667/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [67, 65, 35], ⟨359, true, (91247/250000)⟩⟩, ⟨.polynomial 4, [74, 11, 42, 13, 58], ⟨25, true, (82817/250000)⟩⟩, ⟨.polynomial 106, [9, 71, 45, 22, 55], ⟨247, true, (296993/1000000)⟩⟩, ⟨.polynomial 106, [25, 56, 10, 72, 23], ⟨249, false, (665449/1000000)⟩⟩, ⟨.polynomial 107, [10, 73, 54, 24, 57], ⟨257, true, (256951/1000000)⟩⟩, ⟨.polynomial 107, [26, 58, 11, 74, 25], ⟨259, false, (126229/250000)⟩⟩, ⟨.polynomial 77, [14, 44, 43, 73, 58], ⟨236, true, (317811/1000000)⟩⟩, ⟨.polynomial 49, [15, 73, 44, 8, 59], ⟨237, true, (174073/500000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (174073/500000)⟩, ⟨236, true, (317811/1000000)⟩, ⟨259, false, (126229/250000)⟩, ⟨257, true, (256951/1000000)⟩, ⟨249, false, (665449/1000000)⟩, ⟨247, true, (296993/1000000)⟩, ⟨25, true, (82817/250000)⟩, ⟨359, true, (91247/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 108, [15, 71, 78, 72, 34], ⟨245, true, (223941/1000000)⟩⟩, ⟨.polynomial 109, [0, 58, 16, 71, 5], ⟨145, true, (142691/1000000)⟩⟩, ⟨.polynomial 110, [80, 46, 7, 73, 26], ⟨245, true, (228207/1000000)⟩⟩, ⟨.polynomial 111, [9, 73, 21, 0, 5], ⟨45, true, (219453/1000000)⟩⟩, ⟨.polynomial 112, [68, 26, 7, 79, 13], ⟨256, false, (269967/1000000)⟩⟩, ⟨.polynomial 90, [19, 76, 59, 3, 38], ⟨245, true, (232751/1000000)⟩⟩, ⟨.polynomial 113, [0, 75, 20, 76, 8], ⟨145, true, (167721/1000000)⟩⟩, ⟨.polynomial 114, [17, 46, 82, 30, 34], ⟨156, true, (170483/500000)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (170483/500000)⟩, ⟨145, true, (167721/1000000)⟩, ⟨245, true, (232751/1000000)⟩, ⟨256, false, (269967/1000000)⟩, ⟨45, true, (219453/1000000)⟩, ⟨245, true, (228207/1000000)⟩, ⟨145, true, (142691/1000000)⟩, ⟨245, true, (223941/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨156, true, (170483/500000)⟩, ⟨145, true, (167721/1000000)⟩, ⟨245, true, (232751/1000000)⟩, ⟨256, false, (269967/1000000)⟩, ⟨45, true, (219453/1000000)⟩, ⟨237, true, (174073/500000)⟩, ⟨236, true, (317811/1000000)⟩, ⟨257, true, (256951/1000000)⟩, ⟨25, true, (82817/250000)⟩, ⟨359, true, (91247/250000)⟩, ⟨367, false, (124723/500000)⟩, ⟨357, true, (63131/125000)⟩, ⟨135, true, (802557/1000000)⟩, ⟨134, true, (38873/50000)⟩, ⟨179, false, (521/2500)⟩, ⟨126, true, (520557/1000000)⟩, ⟨234, true, (264831/500000)⟩, ⟨59, true, (350549/1000000)⟩, ⟨15, true, (486047/1000000)⟩, ⟨579, true, (164549/1000000)⟩, ⟨567, false, (212809/1000000)⟩, ⟨157, true, (27491/125000)⟩, ⟨467, false, (10763/62500)⟩, ⟨379, false, (5938/15625)⟩, ⟨357, false, (551093/1000000)⟩, ⟨257, false, (327793/1000000)⟩, ⟨247, false, (395049/1000000)⟩, ⟨136, false, (452051/1000000)⟩, ⟨156, false, (197047/500000)⟩, ⟨146, false, (339223/1000000)⟩, ⟨56, false, (13889/40000)⟩, ⟨567, true, (208647/1000000)⟩, ⟨123, true, (98841/200000)⟩, ⟨136, true, (389401/1000000)⟩, ⟨29, true, (347859/1000000)⟩, ⟨267, true, (225681/1000000)⟩, ⟨27, true, (161859/1000000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 29, 30, 31, 32, 34, 35, 37, 38, 40, 41, 42, 45, 47, 53, 54, 57, 60, 63, 70, 71, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 115, [1, 31, 44, 21, 28], ⟨457, true, (17587/125000)⟩⟩, ⟨.polynomial 79, [33, 43, 16, 46, 28], ⟨127, true, (41753/200000)⟩⟩, ⟨.polynomial 80, [14, 44, 47, 2, 29], ⟨157, true, (47051/200000)⟩⟩, ⟨.polynomial 116, [9, 47, 52, 49, 6], ⟨346, true, (70759/500000)⟩⟩, ⟨.polynomial 12, [53, 37, 19, 0, 33], ⟨236, true, (80981/250000)⟩⟩, ⟨.polynomial 91, [54, 5, 20, 49, 34], ⟨256, true, (236191/1000000)⟩⟩, ⟨.polynomial 91, [55, 6, 21, 50, 9], ⟨146, true, (296783/1000000)⟩⟩, ⟨.polynomial 117, [56, 38, 42, 51, 10], ⟨467, true, (7481/50000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (7481/50000)⟩, ⟨146, true, (296783/1000000)⟩, ⟨256, true, (236191/1000000)⟩, ⟨236, true, (80981/250000)⟩, ⟨346, true, (70759/500000)⟩, ⟨157, true, (47051/200000)⟩, ⟨127, true, (41753/200000)⟩, ⟨457, true, (17587/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 117, [11, 30, 57, 39, 52], ⟨267, false, (291251/1000000)⟩⟩, ⟨.polynomial 92, [55, 2, 42, 53, 37], ⟨346, true, (20241/125000)⟩⟩, ⟨.polynomial 118, [56, 52, 43, 41, 38], ⟨367, true, (57027/250000)⟩⟩, ⟨.polynomial 118, [57, 53, 44, 42, 21], ⟨156, true, (5631/15625)⟩⟩, ⟨.polynomial 119, [48, 23, 63, 17, 37], ⟨37, true, (348159/1000000)⟩⟩, ⟨.polynomial 120, [0, 61, 63, 18, 36], ⟨27, true, (170397/1000000)⟩⟩, ⟨.polynomial 121, [0, 11, 65, 12, 39], ⟨17, true, (90761/500000)⟩⟩, ⟨.polynomial 122, [1, 46, 66, 50, 40], ⟨67, true, (17249/100000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (17249/100000)⟩, ⟨17, true, (90761/500000)⟩, ⟨27, true, (170397/1000000)⟩, ⟨37, true, (348159/1000000)⟩, ⟨156, true, (5631/15625)⟩, ⟨367, true, (57027/250000)⟩, ⟨346, true, (20241/125000)⟩, ⟨267, false, (291251/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 123, [1, 64, 66, 14, 30], ⟨27, true, (21771/125000)⟩⟩, ⟨.polynomial 124, [4, 59, 1, 62, 27], ⟨17, true, (194111/1000000)⟩⟩, ⟨.polynomial 125, [69, 10, 2, 17, 38], ⟨47, true, (7177/40000)⟩⟩, ⟨.polynomial 126, [24, 50, 26, 8, 43], ⟨267, true, (238167/1000000)⟩⟩, ⟨.polynomial 127, [25, 39, 68, 31, 43], ⟨257, true, (8573/31250)⟩⟩, ⟨.polynomial 127, [26, 40, 69, 32, 46], ⟨379, true, (39757/125000)⟩⟩, ⟨.polynomial 128, [27, 64, 2, 67, 32], ⟨127, true, (6831/31250)⟩⟩, ⟨.polynomial 129, [2, 65, 0, 54, 14], ⟨157, true, (122097/500000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (122097/500000)⟩, ⟨127, true, (6831/31250)⟩, ⟨379, true, (39757/125000)⟩, ⟨257, true, (8573/31250)⟩, ⟨267, true, (238167/1000000)⟩, ⟨47, true, (7177/40000)⟩, ⟨17, true, (194111/1000000)⟩, ⟨27, true, (21771/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 130, [49, 38, 72, 0, 1], ⟨579, false, (104309/500000)⟩⟩, ⟨.polynomial 131, [36, 17, 14, 24, 45], ⟨347, true, (101179/200000)⟩⟩, ⟨.polynomial 93, [37, 68, 71, 57, 36], ⟨157, true, (66521/250000)⟩⟩, ⟨.polynomial 132, [44, 5, 77, 36, 2], ⟨39, true, (13943/20000)⟩⟩, ⟨.polynomial 133, [74, 11, 59, 80, 17, 36, 52], ⟨26, true, (5043/25000)⟩⟩, ⟨.polynomial 134, [45, 47, 42, 37, 61, 33, 67], ⟨35, true, (711291/1000000)⟩⟩, ⟨.polynomial 14, [20, 38, 79, 0, 25, 34, 60], ⟨234, true, (549723/1000000)⟩⟩, ⟨.polynomial 135, [0, 82, 5, 39, 36, 35, 57], ⟨35, true, (186757/250000)⟩⟩]
def state45 : List Endpoint := [⟨35, true, (186757/250000)⟩, ⟨234, true, (549723/1000000)⟩, ⟨35, true, (711291/1000000)⟩, ⟨26, true, (5043/25000)⟩, ⟨39, true, (13943/20000)⟩, ⟨157, true, (66521/250000)⟩, ⟨347, true, (101179/200000)⟩, ⟨579, false, (104309/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨35, true, (186757/250000)⟩, ⟨234, true, (549723/1000000)⟩, ⟨26, true, (5043/25000)⟩, ⟨39, true, (13943/20000)⟩, ⟨157, true, (66521/250000)⟩, ⟨347, true, (101179/200000)⟩, ⟨579, false, (104309/500000)⟩, ⟨127, true, (6831/31250)⟩, ⟨379, true, (39757/125000)⟩, ⟨47, true, (7177/40000)⟩, ⟨17, true, (194111/1000000)⟩, ⟨27, true, (21771/125000)⟩, ⟨156, true, (5631/15625)⟩, ⟨267, false, (291251/1000000)⟩, ⟨146, true, (296783/1000000)⟩, ⟨256, true, (236191/1000000)⟩, ⟨236, true, (80981/250000)⟩, ⟨145, true, (167721/1000000)⟩, ⟨245, true, (232751/1000000)⟩, ⟨256, false, (269967/1000000)⟩, ⟨45, true, (219453/1000000)⟩, ⟨237, true, (174073/500000)⟩, ⟨25, true, (82817/250000)⟩, ⟨359, true, (91247/250000)⟩, ⟨367, false, (124723/500000)⟩, ⟨357, true, (63131/125000)⟩, ⟨134, true, (38873/50000)⟩, ⟨126, true, (520557/1000000)⟩, ⟨59, true, (350549/1000000)⟩, ⟨15, true, (486047/1000000)⟩, ⟨567, false, (212809/1000000)⟩, ⟨357, false, (551093/1000000)⟩, ⟨156, false, (197047/500000)⟩, ⟨123, true, (98841/200000)⟩, ⟨136, true, (389401/1000000)⟩, ⟨29, true, (347859/1000000)⟩, ⟨125, false, (5195070373/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 20, 23, 25, 26, 27, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 47, 49, 50, 52, 56, 60, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 136, [14, 22, 27, 20, 47, 29, 37], ⟨56, true, (147037/500000)⟩⟩, ⟨.polynomial 15, [35, 49, 42, 1, 45, 0, 25], ⟨15, true, (33333/62500)⟩⟩, ⟨.polynomial 137, [10, 0, 25, 12, 8, 41, 33], ⟨19, true, (186521/1000000)⟩⟩, ⟨.polynomial 138, [4, 13, 29, 14, 36, 12, 40], ⟨37, true, (377399/1000000)⟩⟩, ⟨.polynomial 139, [16, 15, 31, 52, 19, 14, 40], ⟨67, true, (190427/1000000)⟩⟩, ⟨.polynomial 140, [22, 0, 19, 53, 48, 15, 37], ⟨47, true, (98443/500000)⟩⟩, ⟨.polynomial 141, [18, 41, 33, 34, 21, 3, 42], ⟨69, true, (426749/1000000)⟩⟩, ⟨.polynomial 142, [24, 0, 21, 35, 50, 4, 39], ⟨49, true, (61203/125000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (61203/125000)⟩, ⟨69, true, (426749/1000000)⟩, ⟨47, true, (98443/500000)⟩, ⟨67, true, (190427/1000000)⟩, ⟨37, true, (377399/1000000)⟩, ⟨19, true, (186521/1000000)⟩, ⟨15, true, (33333/62500)⟩, ⟨56, true, (147037/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 143, [38, 45, 49, 26, 12, 55, 20], ⟨247, false, (388847/1000000)⟩⟩, ⟨.polynomial 144, [14, 11, 3, 25, 5, 56, 22], ⟨34, true, (689863/1000000)⟩⟩, ⟨.polynomial 145, [35, 12, 58, 26, 6, 25, 50], ⟨267, true, (126151/500000)⟩⟩, ⟨.polynomial 146, [34, 13, 39, 27, 14, 26, 51], ⟨269, true, (200707/500000)⟩⟩, ⟨.polynomial 147, [57, 0, 54, 28, 35, 59, 31], ⟨349, true, (420961/1000000)⟩⟩, ⟨.polynomial 94, [51, 4, 3, 59, 0, 24, 34], ⟨49, false, (266757/500000)⟩⟩, ⟨.polynomial 94, [4, 60, 1, 25, 6, 35, 52], ⟨247, true, (11577/31250)⟩⟩, ⟨.polynomial 148, [35, 61, 57, 26, 43, 0, 1], ⟨257, true, (31203/100000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (31203/100000)⟩, ⟨247, true, (11577/31250)⟩, ⟨49, false, (266757/500000)⟩, ⟨349, true, (420961/1000000)⟩, ⟨269, true, (200707/500000)⟩, ⟨267, true, (126151/500000)⟩, ⟨34, true, (689863/1000000)⟩, ⟨247, false, (388847/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨257, true, (31203/100000)⟩, ⟨267, true, (126151/500000)⟩, ⟨247, false, (388847/1000000)⟩, ⟨127, true, (6831/31250)⟩, ⟨146, true, (296783/1000000)⟩, ⟨145, true, (167721/1000000)⟩, ⟨156, false, (197047/500000)⟩, ⟨456, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 5, 7, 23, 30, 33, 48, 59] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 149, [6, 2, 4, 0, 7, 3, 1], ⟨145, false, (159761/1000000)⟩⟩]
def state48 : List Endpoint := [⟨145, false, (159761/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 6) (u := 0) (low := (167721/1000000)) (high := (159761/1000000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmmp
