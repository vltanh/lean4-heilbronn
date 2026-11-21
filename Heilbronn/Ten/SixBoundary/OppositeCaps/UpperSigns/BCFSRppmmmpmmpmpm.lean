module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmmpmp

/-! The scalar contradiction of the BC/FS route Rppmmmpmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmmpmpm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,2) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1626575802751/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7131231336381/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-221117636089/2008000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-129661743/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((176022099/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3676809807/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-16290490546759/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16391794959/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-114003717047/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-21780617343/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((56431236487/1255000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (21768312911/31500500000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨37, false, (5214729981/7875125000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (11182841670507/31375000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (41807199197347/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1136667741/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨245, true, (5791445079/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (16211085561/125000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (221117636089/2008000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25221050225811/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5660101799/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21768312911/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21768312911/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25840398201/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25840398201/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (21673618141/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((21673618141/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (79795139802653/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((79795139802653/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (18834112950453/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((18834112950453/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12927252577/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12927252577/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25840398201/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25840398201/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25709054921/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25709054921/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (25840398201/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((25840398201/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51982037817/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51982037817/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (5214729981/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((5214729981/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52416653353/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52416653353/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (36654849/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((36654849/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (80333789776317/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((80333789776317/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (11182841670507/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-11182841670507/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (41807199197347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-41807199197347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1136667741/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1136667741/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (289179/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-289179/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5791445079/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5791445079/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (16211085561/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-16211085561/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (221117636089/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-221117636089/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (25221050225811/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25221050225811/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5660101799/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5660101799/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 8 0 2 5 7
def clause : Clause := [[(1,[25, 478]), (-1,[257, 48]), (-1,[57, 248]), (-1,[27, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 2 3 4 5 1
def clause : Clause := [[(1,[345, 12]), (-1,[145, 23]), (1,[135, 24]), (-1,[134, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(1,[34, 145]), (-1,[45, 134]), (1,[14, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 2 5 8 9
def clause : Clause := [[(-1,[258, 369]), (-1,[589, 236]), (1,[289, 356]), (-1,[259, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.2
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    signed_clause hs C104.terms (by
      have h := p.upper_area.1
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 80, 30], ⟨89, true, (148059/500000)⟩⟩, ⟨.polynomial 1, [9, 56, 44], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [103, 88, 101, 95, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [98, 84, 96, 91, 22], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [90, 87, 89, 88, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [106, 63, 100, 80, 21], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [69, 60, 67, 65, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [69, 57, 67, 63, 11], ⟨346, true, (30047/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (30047/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨89, true, (148059/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 58, 65, 64, 12], ⟨356, true, (142319/1000000)⟩⟩, ⟨.polynomial 9, [104, 78, 96, 88, 37], ⟨357, true, (35341/250000)⟩⟩, ⟨.polynomial 10, [97, 78, 96, 79, 38], ⟨578, true, (35341/250000)⟩⟩, ⟨.polynomial 11, [6, 44, 97, 48, 12], ⟨59, true, (1778/15625)⟩⟩, ⟨.polynomial 12, [110, 74, 103, 90, 26], ⟨13, true, (57459/500000)⟩⟩, ⟨.polynomial 13, [91, 56, 86, 68, 21], ⟨127, true, (197859/1000000)⟩⟩, ⟨.polynomial 14, [73, 57, 69, 62, 22], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 15, [77, 52, 68, 63, 22], ⟨149, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨13, true, (57459/500000)⟩, ⟨59, true, (1778/15625)⟩, ⟨578, true, (35341/250000)⟩, ⟨357, true, (35341/250000)⟩, ⟨356, true, (142319/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [110, 59, 106, 71, 14], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [2, 118, 72, 116, 7, 115, 24], ⟨27, true, (115793/1000000)⟩⟩, ⟨.polynomial 18, [92, 112, 64, 119, 87, 114, 43], ⟨247, true, (27759/250000)⟩⟩, ⟨.polynomial 19, [91, 18, 60, 16, 89, 100, 40], ⟨269, true, (3731/31250)⟩⟩, ⟨.polynomial 20, [57, 14, 73, 106, 77, 104, 27], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 21, [53, 121, 102, 94, 105, 93, 34], ⟨16, true, (14613/100000)⟩⟩, ⟨.polynomial 22, [78, 3, 74, 95, 77, 94, 39], ⟨167, true, (136457/1000000)⟩⟩, ⟨.polynomial 23, [79, 93, 73, 96, 76, 95, 40], ⟨169, true, (85829/500000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (85829/500000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨16, true, (14613/100000)⟩, ⟨89, true, (10001/31250)⟩, ⟨269, true, (3731/31250)⟩, ⟨247, true, (27759/250000)⟩, ⟨27, true, (115793/1000000)⟩, ⟨17, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 93, 67, 103, 79, 98, 36], ⟨347, true, (173723/1000000)⟩⟩, ⟨.polynomial 25, [117, 91, 70, 122, 111, 97, 46], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [122, 95, 89, 8, 118, 102, 51], ⟨247, true, (36943/250000)⟩⟩, ⟨.polynomial 27, [115, 80, 62, 14, 15, 83, 34], ⟨69, true, (137463/1000000)⟩⟩, ⟨.polynomial 28, [116, 77, 109, 18, 114, 80, 52], ⟨568, true, (156507/1000000)⟩⟩, ⟨.polynomial 29, [108, 72, 98, 91, 105, 77, 43], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 30, [95, 14, 59, 103, 94, 73, 33], ⟨279, true, (147741/1000000)⟩⟩, ⟨.polynomial 31, [132, 78, 126, 103, 130, 23, 47], ⟨46, true, (76433/500000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (76433/500000)⟩, ⟨279, true, (147741/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (156507/1000000)⟩, ⟨69, true, (137463/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (173723/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [101, 121, 119, 103, 14, 77, 60], ⟨478, true, (97893/1000000)⟩⟩, ⟨.polynomial 33, [89, 72, 9, 94, 83, 75, 37], ⟨468, true, (4269/40000)⟩⟩, ⟨.polynomial 34, [27, 116, 120, 86, 28, 70, 59], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 35, [98, 12, 83, 87, 97, 71, 42], ⟨467, true, (105969/1000000)⟩⟩, ⟨.polynomial 36, [74, 86, 90, 71, 29, 12, 43], ⟨689, true, (37187/250000)⟩⟩, ⟨.polynomial 37, [96, 66, 74, 86, 90, 26, 43], ⟨178, true, (149579/1000000)⟩⟩, ⟨.polynomial 38, [100, 67, 92, 78, 99, 69, 41], ⟨379, true, (131659/1000000)⟩⟩, ⟨.polynomial 39, [138, 68, 108, 18, 126, 103, 39], ⟨27, true, (29541/250000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (29541/250000)⟩, ⟨379, true, (131659/1000000)⟩, ⟨178, true, (149579/1000000)⟩, ⟨689, true, (37187/250000)⟩, ⟨467, true, (105969/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨468, true, (4269/40000)⟩, ⟨478, true, (97893/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (29541/250000)⟩, ⟨379, true, (131659/1000000)⟩, ⟨178, true, (149579/1000000)⟩, ⟨689, true, (37187/250000)⟩, ⟨467, true, (105969/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨468, true, (4269/40000)⟩, ⟨478, true, (97893/1000000)⟩, ⟨46, true, (76433/500000)⟩, ⟨279, true, (147741/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (156507/1000000)⟩, ⟨69, true, (137463/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (173723/1000000)⟩, ⟨169, true, (85829/500000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨16, true, (14613/100000)⟩, ⟨89, true, (10001/31250)⟩, ⟨269, true, (3731/31250)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨578, true, (35341/250000)⟩, ⟨356, true, (142319/1000000)⟩, ⟨346, true, (30047/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (21768312911/31500500000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨245, true, (5791445079/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 31, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 72, 74, 76, 77, 80, 83, 84, 85, 86, 88, 90, 91, 92, 94, 96, 99, 101, 102, 103, 106, 107, 109, 112, 113, 114, 115, 117, 121, 123, 126, 127, 128, 130, 132, 135, 138, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 60, 63, 19, 91, 3, 32], ⟨67, true, (20127/200000)⟩⟩, ⟨.polynomial 41, [1, 92, 83], ⟨25, true, (76041/250000)⟩⟩, ⟨.polynomial 42, [32, 1, 75], ⟨37, true, (148437/500000)⟩⟩, ⟨.polynomial 43, [96, 24, 69], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 44, [12, 92, 10], ⟨48, true, (352591/1000000)⟩⟩, ⟨.polynomial 45, [96, 4, 68], ⟨56, true, (57327/200000)⟩⟩, ⟨.polynomial 46, [97, 57, 31], ⟨78, false, (642131/1000000)⟩⟩, ⟨.polynomial 47, [25, 95, 68], ⟨18, true, (33213/100000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (33213/100000)⟩, ⟨78, false, (642131/1000000)⟩, ⟨56, true, (57327/200000)⟩, ⟨48, true, (352591/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (148437/500000)⟩, ⟨25, true, (76041/250000)⟩, ⟨67, true, (20127/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [7, 96, 13], ⟨78, true, (289569/1000000)⟩⟩, ⟨.polynomial 49, [96, 92, 36], ⟨234, true, (67247/200000)⟩⟩, ⟨.polynomial 50, [97, 24, 36], ⟨235, true, (183489/500000)⟩⟩, ⟨.polynomial 51, [94, 91, 17], ⟨248, true, (11709/40000)⟩⟩, ⟨.polynomial 52, [25, 21, 77], ⟨249, true, (388513/1000000)⟩⟩, ⟨.polynomial 53, [27, 93, 24], ⟨258, true, (190583/500000)⟩⟩, ⟨.polynomial 54, [96, 23, 76], ⟨259, true, (333741/1000000)⟩⟩, ⟨.polynomial 55, [96, 95, 20], ⟨278, true, (140967/500000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (140967/500000)⟩, ⟨259, true, (333741/1000000)⟩, ⟨258, true, (190583/500000)⟩, ⟨249, true, (388513/1000000)⟩, ⟨248, true, (11709/40000)⟩, ⟨235, true, (183489/500000)⟩, ⟨234, true, (67247/200000)⟩, ⟨78, true, (289569/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [31, 17, 81], ⟨349, true, (199191/500000)⟩⟩, ⟨.polynomial 57, [27, 18, 79], ⟨359, true, (91803/250000)⟩⟩, ⟨.polynomial 58, [93, 91, 35], ⟨137, true, (322457/1000000)⟩⟩, ⟨.polynomial 59, [94, 90, 35], ⟨139, true, (178829/500000)⟩⟩, ⟨.polynomial 60, [86, 24, 37], ⟨146, true, (167713/500000)⟩⟩, ⟨.polynomial 61, [87, 28, 23], ⟨148, true, (42559/125000)⟩⟩, ⟨.polynomial 62, [29, 87, 82], ⟨489, true, (283893/1000000)⟩⟩, ⟨.polynomial 63, [46, 86, 40], ⟨156, true, (342407/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (342407/1000000)⟩, ⟨489, true, (283893/1000000)⟩, ⟨148, true, (42559/125000)⟩, ⟨146, true, (167713/500000)⟩, ⟨139, true, (178829/500000)⟩, ⟨137, true, (322457/1000000)⟩, ⟨359, true, (91803/250000)⟩, ⟨349, true, (199191/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [16, 61], ⟨13, true, (68619/500000)⟩⟩, ⟨.polynomial 65, [10, 84], ⟨59, true, (124913/1000000)⟩⟩, ⟨.polynomial 66, [18, 19], ⟨17, true, (123653/1000000)⟩⟩, ⟨.polynomial 67, [17], ⟨123, true, (67247/200000)⟩⟩, ⟨.polynomial 68, [104], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [88, 111, 120, 29, 126, 85], ⟨37, false, (121659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [89, 112, 121, 30, 61, 81], ⟨78, false, (75851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [90, 113, 122, 31, 126, 20], ⟨357, true, (77073/500000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (77073/500000)⟩, ⟨78, false, (75851/125000)⟩, ⟨37, false, (121659/200000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩, ⟨17, true, (123653/1000000)⟩, ⟨59, true, (124913/1000000)⟩, ⟨13, true, (68619/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [91, 114, 123, 32, 7, 4, 71], ⟨137, false, (553017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [92, 115, 124, 33, 62, 119, 61], ⟨378, true, (24323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [93, 116, 125, 34, 29, 22, 102], ⟨478, true, (39933/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [94, 117, 126, 35, 125, 21], ⟨578, true, (9763/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 62, 30, 66, 125, 16, 100], ⟨169, true, (179549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 5, 128, 34, 126, 17, 101], ⟨179, true, (121081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 111, 37, 68, 128, 66, 2], ⟨568, true, (104563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [94, 110, 51, 69, 34, 116, 16], ⟨468, true, (4567/31250)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (4567/31250)⟩, ⟨568, true, (104563/500000)⟩, ⟨179, true, (121081/1000000)⟩, ⟨169, true, (179549/1000000)⟩, ⟨578, true, (9763/62500)⟩, ⟨478, true, (39933/250000)⟩, ⟨378, true, (24323/250000)⟩, ⟨137, false, (553017/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [95, 111, 52, 70, 31, 6, 100], ⟨678, true, (115871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [95, 107, 14, 134, 70, 118, 115], ⟨378, true, (116491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [95, 2, 130, 50, 139, 32, 128], ⟨236, true, (123041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [12, 2, 131, 42, 137, 112, 111], ⟨456, true, (128517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [93, 71, 127, 1, 42, 139, 138], ⟨56, true, (171603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [92, 116, 65, 2, 33, 122, 22], ⟨468, true, (7443/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [93, 117, 66, 3, 30, 4, 106], ⟨678, true, (120059/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [92, 1, 127, 130, 143, 43, 39], ⟨16, true, (30859/200000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (30859/200000)⟩, ⟨678, true, (120059/1000000)⟩, ⟨468, true, (7443/50000)⟩, ⟨56, true, (171603/500000)⟩, ⟨456, true, (128517/1000000)⟩, ⟨236, true, (123041/1000000)⟩, ⟨378, true, (116491/1000000)⟩, ⟨678, true, (115871/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨16, true, (30859/200000)⟩, ⟨678, true, (120059/1000000)⟩, ⟨468, true, (7443/50000)⟩, ⟨56, true, (171603/500000)⟩, ⟨456, true, (128517/1000000)⟩, ⟨236, true, (123041/1000000)⟩, ⟨568, true, (104563/500000)⟩, ⟨179, true, (121081/1000000)⟩, ⟨169, true, (179549/1000000)⟩, ⟨578, true, (9763/62500)⟩, ⟨478, true, (39933/250000)⟩, ⟨137, false, (553017/1000000)⟩, ⟨357, true, (77073/500000)⟩, ⟨78, false, (75851/125000)⟩, ⟨37, false, (121659/200000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩, ⟨59, true, (124913/1000000)⟩, ⟨156, true, (342407/1000000)⟩, ⟨489, true, (283893/1000000)⟩, ⟨148, true, (42559/125000)⟩, ⟨146, true, (167713/500000)⟩, ⟨139, true, (178829/500000)⟩, ⟨137, true, (322457/1000000)⟩, ⟨359, true, (91803/250000)⟩, ⟨349, true, (199191/500000)⟩, ⟨249, true, (388513/1000000)⟩, ⟨234, true, (67247/200000)⟩, ⟨18, true, (33213/100000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨25, true, (76041/250000)⟩, ⟨379, true, (131659/1000000)⟩, ⟨178, true, (149579/1000000)⟩, ⟨279, true, (147741/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨356, true, (142319/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (21768312911/31500500000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨245, true, (5791445079/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 35, 38, 40, 44, 46, 49, 50, 57, 61, 62, 65, 70, 71, 72, 74, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 136, 137, 139, 141, 142, 144, 145] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [56, 2, 87, 89, 88, 77, 9], ⟨567, true, (50953/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 39, 40, 89, 28, 87, 86], ⟨347, true, (108977/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 40, 41, 90, 91, 6, 23], ⟨467, true, (64617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 77, 26, 1, 86, 81], ⟨157, true, (119073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 78, 27, 2, 28, 79, 76], ⟨579, true, (24419/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [55, 23, 87, 45, 104, 35, 103], ⟨26, true, (23081/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 2, 29, 18, 105, 36, 104], ⟨27, true, (34137/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [55, 78, 87, 89, 38, 14, 77], ⟨679, true, (103339/1000000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (103339/1000000)⟩, ⟨27, true, (34137/200000)⟩, ⟨26, true, (23081/200000)⟩, ⟨579, true, (24419/200000)⟩, ⟨157, true, (119073/1000000)⟩, ⟨467, true, (64617/500000)⟩, ⟨347, true, (108977/500000)⟩, ⟨567, true, (50953/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [55, 16, 87, 90, 93, 33], ⟨346, true, (7989/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 17, 88, 91, 92, 33], ⟨356, true, (155221/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [57, 18, 89, 92, 61, 47], ⟨146, false, (603567/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 19, 90, 93, 95, 31, 30], ⟨468, true, (78559/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 20, 91, 94, 62, 84], ⟨156, false, (121297/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 49, 10, 87, 97, 94, 93], ⟨378, true, (5313/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [59, 84, 87, 24, 43, 42, 108], ⟨17, true, (37949/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 85, 88, 25, 100, 96, 37], ⟨137, true, (176677/500000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (176677/500000)⟩, ⟨17, true, (37949/250000)⟩, ⟨378, true, (5313/40000)⟩, ⟨156, false, (121297/200000)⟩, ⟨468, true, (78559/500000)⟩, ⟨146, false, (603567/1000000)⟩, ⟨356, true, (155221/1000000)⟩, ⟨346, true, (7989/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [61, 86, 89, 26, 7, 96, 95], ⟨367, true, (51013/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 87, 90, 27, 38, 88, 25], ⟨167, true, (7293/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 0, 17, 14, 104, 103, 9], ⟨347, true, (113243/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 89, 14, 28, 37, 90, 27], ⟨167, true, (9133/62500)⟩⟩, ⟨.polynomial 69, [3, 19], ⟨35, true, (355391/500000)⟩⟩, ⟨.polynomial 70, [20, 22], ⟨58, true, (145763/200000)⟩⟩, ⟨.polynomial 71, [5, 19], ⟨134, true, (73811/100000)⟩⟩, ⟨.polynomial 72, [6, 22], ⟨135, true, (355391/500000)⟩⟩]
def state13 : List Endpoint := [⟨135, true, (355391/500000)⟩, ⟨134, true, (73811/100000)⟩, ⟨58, true, (145763/200000)⟩, ⟨35, true, (355391/500000)⟩, ⟨167, true, (9133/62500)⟩, ⟨347, true, (113243/500000)⟩, ⟨167, true, (7293/50000)⟩, ⟨367, true, (51013/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [17, 119, 112], ⟨25, true, (71337/200000)⟩⟩, ⟨.polynomial 74, [121, 10, 99], ⟨14, true, (84449/250000)⟩⟩, ⟨.polynomial 75, [26, 119, 97], ⟨18, true, (68059/200000)⟩⟩, ⟨.polynomial 76, [32, 62, 17], ⟨235, true, (409921/1000000)⟩⟩, ⟨.polynomial 77, [117, 115, 16], ⟨248, true, (171559/500000)⟩⟩, ⟨.polynomial 78, [64, 116, 35], ⟨258, true, (86757/200000)⟩⟩, ⟨.polynomial 79, [118, 63, 25], ⟨259, true, (90709/250000)⟩⟩, ⟨.polynomial 80, [43, 62, 26], ⟨359, true, (4079/10000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (4079/10000)⟩, ⟨259, true, (90709/250000)⟩, ⟨258, true, (86757/200000)⟩, ⟨248, true, (171559/500000)⟩, ⟨235, true, (409921/1000000)⟩, ⟨18, true, (68059/200000)⟩, ⟨14, true, (84449/250000)⟩, ⟨25, true, (71337/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨359, true, (4079/10000)⟩, ⟨259, true, (90709/250000)⟩, ⟨258, true, (86757/200000)⟩, ⟨248, true, (171559/500000)⟩, ⟨235, true, (409921/1000000)⟩, ⟨18, true, (68059/200000)⟩, ⟨14, true, (84449/250000)⟩, ⟨25, true, (71337/200000)⟩, ⟨135, true, (355391/500000)⟩, ⟨134, true, (73811/100000)⟩, ⟨58, true, (145763/200000)⟩, ⟨35, true, (355391/500000)⟩, ⟨167, true, (9133/62500)⟩, ⟨347, true, (113243/500000)⟩, ⟨367, true, (51013/500000)⟩, ⟨137, true, (176677/500000)⟩, ⟨378, true, (5313/40000)⟩, ⟨156, false, (121297/200000)⟩, ⟨468, true, (78559/500000)⟩, ⟨146, false, (603567/1000000)⟩, ⟨679, true, (103339/1000000)⟩, ⟨26, true, (23081/200000)⟩, ⟨579, true, (24419/200000)⟩, ⟨157, true, (119073/1000000)⟩, ⟨467, true, (64617/500000)⟩, ⟨567, true, (50953/500000)⟩, ⟨678, true, (120059/1000000)⟩, ⟨56, true, (171603/500000)⟩, ⟨456, true, (128517/1000000)⟩, ⟨236, true, (123041/1000000)⟩, ⟨179, true, (121081/1000000)⟩, ⟨169, true, (179549/1000000)⟩, ⟨578, true, (9763/62500)⟩, ⟨478, true, (39933/250000)⟩, ⟨137, false, (553017/1000000)⟩, ⟨78, false, (75851/125000)⟩, ⟨37, false, (121659/200000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩, ⟨59, true, (124913/1000000)⟩, ⟨249, true, (388513/1000000)⟩, ⟨178, true, (149579/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (21768312911/31500500000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨245, true, (5791445079/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 24, 26, 27, 28, 29, 31, 33, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 58, 64, 66, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [82, 79, 31], ⟨139, true, (365549/1000000)⟩⟩, ⟨.polynomial 82, [75, 25, 13], ⟨146, true, (184181/500000)⟩⟩, ⟨.polynomial 83, [25, 34, 43], ⟨158, true, (21243/50000)⟩⟩, ⟨.polynomial 84, [28, 25, 23], ⟨569, true, (16367/50000)⟩⟩, ⟨.polynomial 85, [36, 26, 75], ⟨589, true, (371303/1000000)⟩⟩, ⟨.polynomial 3, [16, 95, 49, 32, 68], ⟨36, true, (113477/1000000)⟩⟩, ⟨.polynomial 4, [16, 97, 45, 11, 68], ⟨15, true, (125827/1000000)⟩⟩, ⟨.polynomial 5, [103, 50, 18, 96, 67], ⟨38, true, (101737/1000000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (101737/1000000)⟩, ⟨15, true, (125827/1000000)⟩, ⟨36, true, (113477/1000000)⟩, ⟨589, true, (371303/1000000)⟩, ⟨569, true, (16367/50000)⟩, ⟨158, true, (21243/50000)⟩, ⟨146, true, (184181/500000)⟩, ⟨139, true, (365549/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [92, 89, 91, 16, 60], ⟨358, true, (11473/100000)⟩⟩, ⟨.polynomial 86, [18, 23, 22, 91, 43], ⟨346, true, (174261/1000000)⟩⟩, ⟨.polynomial 9, [21, 95, 102, 14, 80], ⟨357, true, (20353/125000)⟩⟩, ⟨.polynomial 10, [103, 13, 21, 96, 81], ⟨578, true, (168911/1000000)⟩⟩, ⟨.polynomial 11, [5, 7, 22, 85, 58], ⟨59, true, (139579/1000000)⟩⟩, ⟨.polynomial 12, [108, 22, 19, 51, 71], ⟨13, true, (207899/1000000)⟩⟩, ⟨.polynomial 87, [0, 88, 20, 29, 66], ⟨17, true, (158239/1000000)⟩⟩, ⟨.polynomial 88, [1, 88, 106, 23, 64], ⟨15, true, (134373/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (134373/1000000)⟩, ⟨17, true, (158239/1000000)⟩, ⟨13, true, (207899/1000000)⟩, ⟨59, true, (139579/1000000)⟩, ⟨578, true, (168911/1000000)⟩, ⟨357, true, (20353/125000)⟩, ⟨346, true, (174261/1000000)⟩, ⟨358, true, (11473/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [54, 14, 103, 98, 68], ⟨126, true, (8107/40000)⟩⟩, ⟨.polynomial 13, [55, 91, 104, 32, 69], ⟨127, true, (134419/500000)⟩⟩, ⟨.polynomial 14, [26, 92, 33, 96, 70], ⟨157, true, (125207/1000000)⟩⟩, ⟨.polynomial 15, [28, 92, 18, 97, 70], ⟨149, true, (64913/500000)⟩⟩, ⟨.polynomial 90, [98, 116, 29, 27, 57, 89, 71], ⟨24, true, (211507/1000000)⟩⟩, ⟨.polynomial 91, [59, 31, 102, 28, 110, 5, 88], ⟨128, true, (203689/500000)⟩⟩, ⟨.polynomial 20, [95, 14, 21, 32, 22, 27, 73], ⟨89, true, (236559/500000)⟩⟩, ⟨.polynomial 92, [48, 15, 37, 33, 12, 113, 58], ⟨356, true, (164579/1000000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (164579/1000000)⟩, ⟨89, true, (236559/500000)⟩, ⟨128, true, (203689/500000)⟩, ⟨24, true, (211507/1000000)⟩, ⟨149, true, (64913/500000)⟩, ⟨157, true, (125207/1000000)⟩, ⟨127, true, (134419/500000)⟩, ⟨126, true, (8107/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [96, 3, 114, 111, 29, 110, 81], ⟨16, true, (39813/250000)⟩⟩, ⟨.polynomial 22, [107, 67, 39, 112, 40, 111, 86], ⟨167, true, (160021/1000000)⟩⟩, ⟨.polynomial 23, [108, 66, 105, 113, 25, 112, 87], ⟨169, true, (187753/1000000)⟩⟩, ⟨.polynomial 93, [34, 42, 112, 13, 119, 65, 78], ⟨27, true, (20153/100000)⟩⟩, ⟨.polynomial 27, [55, 27, 24, 14, 15, 110, 79], ⟨69, true, (235589/1000000)⟩⟩, ⟨.polynomial 94, [117, 111, 57, 67, 115, 37, 81], ⟨256, true, (5769/40000)⟩⟩, ⟨.polynomial 95, [118, 45, 107, 68, 115, 39, 81], ⟨247, true, (11757/62500)⟩⟩, ⟨.polynomial 96, [1, 46, 56, 69, 116, 113, 82], ⟨267, true, (107103/1000000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (107103/1000000)⟩, ⟨247, true, (11757/62500)⟩, ⟨256, true, (5769/40000)⟩, ⟨69, true, (235589/1000000)⟩, ⟨27, true, (20153/100000)⟩, ⟨169, true, (187753/1000000)⟩, ⟨167, true, (160021/1000000)⟩, ⟨16, true, (39813/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [2, 31, 28, 70, 33, 114, 83], ⟨269, true, (11211/50000)⟩⟩, ⟨.polynomial 28, [60, 49, 123, 22, 43, 47, 69], ⟨568, true, (111037/500000)⟩⟩, ⟨.polynomial 98, [10, 108, 59, 43, 48, 112, 53], ⟨357, true, (85429/500000)⟩⟩, ⟨.polynomial 31, [131, 63, 46, 121, 42, 25, 95], ⟨46, true, (93103/500000)⟩⟩, ⟨.polynomial 99, [109, 49, 35, 113, 36, 110, 87], ⟨479, true, (106097/1000000)⟩⟩, ⟨.polynomial 100, [133, 3, 41, 127, 44, 117, 104], ⟨268, true, (104903/1000000)⟩⟩, ⟨.polynomial 36, [35, 117, 119, 34, 29, 11, 89], ⟨689, true, (43463/250000)⟩⟩, ⟨.polynomial 37, [47, 110, 112, 55, 38, 27, 89], ⟨178, true, (11637/62500)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (11637/62500)⟩, ⟨689, true, (43463/250000)⟩, ⟨268, true, (104903/1000000)⟩, ⟨479, true, (106097/1000000)⟩, ⟨46, true, (93103/500000)⟩, ⟨357, true, (85429/500000)⟩, ⟨568, true, (111037/500000)⟩, ⟨269, true, (11211/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨178, true, (11637/62500)⟩, ⟨689, true, (43463/250000)⟩, ⟨268, true, (104903/1000000)⟩, ⟨479, true, (106097/1000000)⟩, ⟨46, true, (93103/500000)⟩, ⟨357, true, (85429/500000)⟩, ⟨568, true, (111037/500000)⟩, ⟨269, true, (11211/50000)⟩, ⟨267, true, (107103/1000000)⟩, ⟨247, true, (11757/62500)⟩, ⟨256, true, (5769/40000)⟩, ⟨69, true, (235589/1000000)⟩, ⟨27, true, (20153/100000)⟩, ⟨169, true, (187753/1000000)⟩, ⟨167, true, (160021/1000000)⟩, ⟨16, true, (39813/250000)⟩, ⟨356, true, (164579/1000000)⟩, ⟨89, true, (236559/500000)⟩, ⟨128, true, (203689/500000)⟩, ⟨149, true, (64913/500000)⟩, ⟨157, true, (125207/1000000)⟩, ⟨127, true, (134419/500000)⟩, ⟨126, true, (8107/40000)⟩, ⟨15, true, (134373/1000000)⟩, ⟨17, true, (158239/1000000)⟩, ⟨13, true, (207899/1000000)⟩, ⟨346, true, (174261/1000000)⟩, ⟨358, true, (11473/100000)⟩, ⟨38, true, (101737/1000000)⟩, ⟨36, true, (113477/1000000)⟩, ⟨248, true, (171559/500000)⟩, ⟨18, true, (68059/200000)⟩, ⟨135, true, (355391/500000)⟩, ⟨134, true, (73811/100000)⟩, ⟨58, true, (145763/200000)⟩, ⟨367, true, (51013/500000)⟩, ⟨378, true, (5313/40000)⟩, ⟨156, false, (121297/200000)⟩, ⟨468, true, (78559/500000)⟩, ⟨26, true, (23081/200000)⟩, ⟨579, true, (24419/200000)⟩, ⟨467, true, (64617/500000)⟩, ⟨567, true, (50953/500000)⟩, ⟨678, true, (120059/1000000)⟩, ⟨56, true, (171603/500000)⟩, ⟨236, true, (123041/1000000)⟩, ⟨179, true, (121081/1000000)⟩, ⟨478, true, (39933/250000)⟩, ⟨37, false, (121659/200000)⟩, ⟨589, false, (21768312911/31500500000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 34, 43, 45, 48, 49, 50, 54, 56, 57, 58, 61, 62, 64, 65, 66, 67, 69, 70, 73, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [23, 74, 31, 40, 34, 46, 50], ⟨79, true, (86729/500000)⟩⟩, ⟨.polynomial 102, [91, 75, 19, 4, 31, 47, 53], ⟨279, true, (36801/200000)⟩⟩, ⟨.polynomial 38, [35, 76, 86, 5, 88, 48, 54], ⟨379, true, (36357/250000)⟩⟩, ⟨.polynomial 40, [47, 77, 45, 20, 97, 4, 52], ⟨67, true, (139353/1000000)⟩⟩, ⟨.polynomial 41, [16, 98, 92], ⟨25, true, (38753/100000)⟩⟩, ⟨.polynomial 42, [34, 1, 40], ⟨37, true, (44357/125000)⟩⟩, ⟨.polynomial 43, [101, 30, 83], ⟨14, true, (344239/1000000)⟩⟩, ⟨.polynomial 44, [11, 99, 45], ⟨48, true, (109081/250000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (109081/250000)⟩, ⟨14, true, (344239/1000000)⟩, ⟨37, true, (44357/125000)⟩, ⟨25, true, (38753/100000)⟩, ⟨67, true, (139353/1000000)⟩, ⟨379, true, (36357/250000)⟩, ⟨279, true, (36801/200000)⟩, ⟨79, true, (86729/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [23, 100, 83], ⟨18, true, (86313/250000)⟩⟩, ⟨.polynomial 48, [5, 101, 52], ⟨78, true, (88103/250000)⟩⟩, ⟨.polynomial 49, [55, 99, 36], ⟨234, true, (195151/500000)⟩⟩, ⟨.polynomial 103, [56, 19, 46], ⟨237, true, (33217/100000)⟩⟩, ⟨.polynomial 51, [101, 14, 50], ⟨248, true, (355021/1000000)⟩⟩, ⟨.polynomial 52, [22, 11, 16], ⟨249, true, (239107/500000)⟩⟩, ⟨.polynomial 53, [24, 16, 20], ⟨258, true, (235601/500000)⟩⟩, ⟨.polynomial 54, [103, 13, 55], ⟨259, true, (3991/10000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (3991/10000)⟩, ⟨258, true, (235601/500000)⟩, ⟨249, true, (239107/500000)⟩, ⟨248, true, (355021/1000000)⟩, ⟨237, true, (33217/100000)⟩, ⟨234, true, (195151/500000)⟩, ⟨78, true, (88103/250000)⟩, ⟨18, true, (86313/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [24, 18, 59], ⟨278, true, (66413/200000)⟩⟩, ⟨.polynomial 57, [22, 14, 57], ⟨359, true, (438381/1000000)⟩⟩, ⟨.polynomial 58, [103, 53, 32], ⟨137, true, (355047/1000000)⟩⟩, ⟨.polynomial 59, [104, 101, 32], ⟨139, true, (373753/1000000)⟩⟩, ⟨.polynomial 60, [97, 61, 34], ⟨146, true, (76451/200000)⟩⟩, ⟨.polynomial 61, [98, 68, 21], ⟨148, true, (109731/250000)⟩⟩, ⟨.polynomial 62, [69, 25, 96], ⟨489, true, (358829/1000000)⟩⟩, ⟨.polynomial 65, [7, 96], ⟨59, true, (239/1600)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (239/1600)⟩, ⟨489, true, (358829/1000000)⟩, ⟨148, true, (109731/250000)⟩, ⟨146, true, (76451/200000)⟩, ⟨139, true, (373753/1000000)⟩, ⟨137, true, (355047/1000000)⟩, ⟨359, true, (438381/1000000)⟩, ⟨278, true, (66413/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [13], ⟨123, true, (195151/500000)⟩⟩, ⟨.polynomial 104, [58], ⟨145, false, (26189/100000)⟩⟩, ⟨.polynomial 68, [58], ⟨345, false, (144609/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [100, 115, 121, 39, 52, 2, 82], ⟨137, false, (33431/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [101, 116, 122, 40, 20, 15, 107], ⟨478, true, (180949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [102, 117, 123, 41, 63, 14], ⟨578, true, (174347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 46, 74, 59, 123, 10, 106], ⟨169, true, (202933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [102, 36, 125, 25, 59, 98], ⟨78, false, (300921/500000)⟩⟩]
def state23 : List Endpoint := [⟨78, false, (300921/500000)⟩, ⟨169, true, (202933/1000000)⟩, ⟨578, true, (174347/1000000)⟩, ⟨478, true, (180949/1000000)⟩, ⟨137, false, (33431/62500)⟩, ⟨345, false, (144609/500000)⟩, ⟨145, false, (26189/100000)⟩, ⟨123, true, (195151/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [103, 37, 126, 26, 125, 12, 108], ⟨179, true, (122789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [81, 68, 29, 62, 67, 60, 3], ⟨568, true, (14303/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [104, 116, 45, 63, 24, 70, 108], ⟨678, true, (13361/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [103, 38, 34, 130, 74, 124, 42], ⟨267, true, (55387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [103, 2, 128, 80, 103], ⟨56, false, (554647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 2, 129, 33, 135, 25, 128], ⟨236, true, (129957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 3, 130, 34, 134, 118, 117], ⟨456, true, (33573/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [104, 65, 128, 1, 51, 33, 134], ⟨67, true, (79277/500000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (79277/500000)⟩, ⟨456, true, (33573/250000)⟩, ⟨236, true, (129957/1000000)⟩, ⟨56, false, (554647/1000000)⟩, ⟨267, true, (55387/500000)⟩, ⟨678, true, (13361/100000)⟩, ⟨568, true, (14303/62500)⟩, ⟨179, true, (122789/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (79277/500000)⟩, ⟨456, true, (33573/250000)⟩, ⟨236, true, (129957/1000000)⟩, ⟨56, false, (554647/1000000)⟩, ⟨267, true, (55387/500000)⟩, ⟨568, true, (14303/62500)⟩, ⟨179, true, (122789/1000000)⟩, ⟨78, false, (300921/500000)⟩, ⟨169, true, (202933/1000000)⟩, ⟨578, true, (174347/1000000)⟩, ⟨478, true, (180949/1000000)⟩, ⟨137, false, (33431/62500)⟩, ⟨345, false, (144609/500000)⟩, ⟨145, false, (26189/100000)⟩, ⟨123, true, (195151/500000)⟩, ⟨59, true, (239/1600)⟩, ⟨489, true, (358829/1000000)⟩, ⟨148, true, (109731/250000)⟩, ⟨146, true, (76451/200000)⟩, ⟨139, true, (373753/1000000)⟩, ⟨137, true, (355047/1000000)⟩, ⟨359, true, (438381/1000000)⟩, ⟨278, true, (66413/200000)⟩, ⟨249, true, (239107/500000)⟩, ⟨248, true, (355021/1000000)⟩, ⟨237, true, (33217/100000)⟩, ⟨234, true, (195151/500000)⟩, ⟨18, true, (86313/250000)⟩, ⟨14, true, (344239/1000000)⟩, ⟨25, true, (38753/100000)⟩, ⟨379, true, (36357/250000)⟩, ⟨279, true, (36801/200000)⟩, ⟨268, true, (104903/1000000)⟩, ⟨479, true, (106097/1000000)⟩, ⟨357, true, (85429/500000)⟩, ⟨269, true, (11211/50000)⟩, ⟨247, true, (11757/62500)⟩, ⟨256, true, (5769/40000)⟩, ⟨167, true, (160021/1000000)⟩, ⟨149, true, (64913/500000)⟩, ⟨157, true, (125207/1000000)⟩, ⟨127, true, (134419/500000)⟩, ⟨126, true, (8107/40000)⟩, ⟨358, true, (11473/100000)⟩, ⟨135, true, (355391/500000)⟩, ⟨134, true, (73811/100000)⟩, ⟨58, true, (145763/200000)⟩, ⟨367, true, (51013/500000)⟩, ⟨378, true, (5313/40000)⟩, ⟨156, false, (121297/200000)⟩, ⟨37, false, (121659/200000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 33, 35, 37, 38, 42, 43, 45, 47, 49, 50, 54, 59, 60, 61, 62, 67, 72, 73, 74, 75, 76, 77, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [64, 82, 35, 2, 24, 86, 16], ⟨468, true, (4281/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [65, 83, 36, 3, 23, 49, 75], ⟨678, true, (26877/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [64, 1, 34, 91, 31, 98, 48], ⟨56, true, (370543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [65, 2, 35, 92, 100, 31, 30], ⟨16, true, (84239/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 3, 36, 93, 92, 84, 13], ⟨567, true, (52231/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 45, 46, 93, 31, 92, 50], ⟨347, true, (234469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [67, 46, 47, 94, 95, 7, 24], ⟨467, true, (69781/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [66, 82, 39, 49, 38, 13, 81], ⟨679, true, (107119/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (107119/1000000)⟩, ⟨467, true, (69781/500000)⟩, ⟨347, true, (234469/1000000)⟩, ⟨567, true, (52231/500000)⟩, ⟨16, true, (84239/500000)⟩, ⟨56, true, (370543/1000000)⟩, ⟨678, true, (26877/200000)⟩, ⟨468, true, (4281/25000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [65, 85, 28, 2, 52, 89], ⟨157, true, (62723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 86, 29, 3, 30, 87, 85], ⟨579, true, (64823/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [66, 1, 30, 44, 108, 39, 107], ⟨27, true, (212307/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [22, 49, 58, 96, 25, 36], ⟨236, true, (132199/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [23, 50, 59, 97, 57, 6], ⟨346, true, (181553/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [67, 21, 95, 98, 57, 34], ⟨356, true, (84043/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [68, 22, 96, 99, 71, 53], ⟨146, false, (601099/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 23, 97, 100, 101, 32, 31], ⟨468, true, (2281/12500)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (2281/12500)⟩, ⟨146, false, (601099/1000000)⟩, ⟨356, true, (84043/500000)⟩, ⟨346, true, (181553/1000000)⟩, ⟨236, true, (132199/1000000)⟩, ⟨27, true, (212307/1000000)⟩, ⟨579, true, (64823/500000)⟩, ⟨157, true, (62723/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [1, 54, 9, 93, 102, 100, 99], ⟨378, true, (27237/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [69, 91, 50, 27, 45, 44, 110], ⟨17, true, (5183/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [70, 92, 51, 28, 63, 102, 37], ⟨137, true, (14639/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [71, 93, 52, 29, 6, 102, 101], ⟨367, true, (104969/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [72, 94, 53, 30, 38, 95, 28], ⟨167, true, (161009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [70, 0, 16, 12, 108, 66, 8], ⟨347, true, (60343/250000)⟩⟩, ⟨.polynomial 69, [2, 17], ⟨35, true, (716281/1000000)⟩⟩, ⟨.polynomial 70, [18, 21], ⟨58, true, (745697/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (745697/1000000)⟩, ⟨35, true, (716281/1000000)⟩, ⟨347, true, (60343/250000)⟩, ⟨167, true, (161009/1000000)⟩, ⟨367, true, (104969/1000000)⟩, ⟨137, true, (14639/40000)⟩, ⟨17, true, (5183/31250)⟩, ⟨378, true, (27237/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [4, 17], ⟨134, true, (751381/1000000)⟩⟩, ⟨.polynomial 72, [5, 20], ⟨135, true, (716281/1000000)⟩⟩, ⟨.polynomial 73, [15, 120, 114], ⟨25, true, (398307/1000000)⟩⟩, ⟨.polynomial 74, [122, 9, 104], ⟨14, true, (21991/62500)⟩⟩, ⟨.polynomial 105, [96, 25, 120], ⟨568, false, (51619/125000)⟩⟩, ⟨.polynomial 75, [25, 121, 104], ⟨18, true, (177239/500000)⟩⟩, ⟨.polynomial 106, [30, 122, 28], ⟨78, true, (385939/1000000)⟩⟩, ⟨.polynomial 107, [19, 120, 18], ⟨234, true, (12711/31250)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (12711/31250)⟩, ⟨78, true, (385939/1000000)⟩, ⟨18, true, (177239/500000)⟩, ⟨568, false, (51619/125000)⟩, ⟨14, true, (21991/62500)⟩, ⟨25, true, (398307/1000000)⟩, ⟨135, true, (716281/1000000)⟩, ⟨134, true, (751381/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨234, true, (12711/31250)⟩, ⟨78, true, (385939/1000000)⟩, ⟨18, true, (177239/500000)⟩, ⟨568, false, (51619/125000)⟩, ⟨14, true, (21991/62500)⟩, ⟨25, true, (398307/1000000)⟩, ⟨135, true, (716281/1000000)⟩, ⟨134, true, (751381/1000000)⟩, ⟨58, true, (745697/1000000)⟩, ⟨35, true, (716281/1000000)⟩, ⟨347, true, (60343/250000)⟩, ⟨167, true, (161009/1000000)⟩, ⟨367, true, (104969/1000000)⟩, ⟨137, true, (14639/40000)⟩, ⟨378, true, (27237/200000)⟩, ⟨468, true, (2281/12500)⟩, ⟨356, true, (84043/500000)⟩, ⟨236, true, (132199/1000000)⟩, ⟨579, true, (64823/500000)⟩, ⟨679, true, (107119/1000000)⟩, ⟨467, true, (69781/500000)⟩, ⟨567, true, (52231/500000)⟩, ⟨56, true, (370543/1000000)⟩, ⟨678, true, (26877/200000)⟩, ⟨67, true, (79277/500000)⟩, ⟨456, true, (33573/250000)⟩, ⟨56, false, (554647/1000000)⟩, ⟨267, true, (55387/500000)⟩, ⟨568, true, (14303/62500)⟩, ⟨179, true, (122789/1000000)⟩, ⟨78, false, (300921/500000)⟩, ⟨169, true, (202933/1000000)⟩, ⟨578, true, (174347/1000000)⟩, ⟨478, true, (180949/1000000)⟩, ⟨137, false, (33431/62500)⟩, ⟨345, false, (144609/500000)⟩, ⟨145, false, (26189/100000)⟩, ⟨123, true, (195151/500000)⟩, ⟨59, true, (239/1600)⟩, ⟨249, true, (239107/500000)⟩, ⟨379, true, (36357/250000)⟩, ⟨279, true, (36801/200000)⟩, ⟨268, true, (104903/1000000)⟩, ⟨357, true, (85429/500000)⟩, ⟨247, true, (11757/62500)⟩, ⟨256, true, (5769/40000)⟩, ⟨358, true, (11473/100000)⟩, ⟨37, false, (121659/200000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 25, 27, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 55, 62, 63, 64, 66, 68, 69, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [17, 45, 16], ⟨235, true, (44451/100000)⟩⟩, ⟨.polynomial 108, [18, 28, 13], ⟨237, true, (173971/500000)⟩⟩, ⟨.polynomial 77, [88, 44, 17], ⟨248, true, (380383/1000000)⟩⟩, ⟨.polynomial 79, [88, 44, 21], ⟨259, true, (406651/1000000)⟩⟩, ⟨.polynomial 80, [47, 44, 22], ⟨359, true, (111483/250000)⟩⟩, ⟨.polynomial 81, [87, 84, 36], ⟨139, true, (388933/1000000)⟩⟩, ⟨.polynomial 82, [80, 26, 17], ⟨146, true, (393571/1000000)⟩⟩, ⟨.polynomial 84, [28, 25, 26], ⟨569, true, (341227/1000000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (341227/1000000)⟩, ⟨146, true, (393571/1000000)⟩, ⟨139, true, (388933/1000000)⟩, ⟨359, true, (111483/250000)⟩, ⟨259, true, (406651/1000000)⟩, ⟨248, true, (380383/1000000)⟩, ⟨237, true, (173971/500000)⟩, ⟨235, true, (44451/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [40, 26, 79], ⟨589, true, (396993/1000000)⟩⟩, ⟨.polynomial 4, [17, 99, 47, 11, 73], ⟨15, true, (139533/1000000)⟩⟩, ⟨.polynomial 5, [105, 56, 19, 98, 72], ⟨38, true, (25659/250000)⟩⟩, ⟨.polynomial 109, [48, 23, 9, 93, 45], ⟨236, true, (2142/15625)⟩⟩, ⟨.polynomial 6, [96, 93, 95, 18, 66], ⟨358, true, (57657/500000)⟩⟩, ⟨.polynomial 86, [20, 25, 23, 95, 47], ⟨346, true, (94709/500000)⟩⟩, ⟨.polynomial 110, [20, 26, 57, 96, 48], ⟨356, true, (17027/100000)⟩⟩, ⟨.polynomial 111, [84, 51, 81, 50, 22], ⟨45, false, (23193/40000)⟩⟩]
def state30 : List Endpoint := [⟨45, false, (23193/40000)⟩, ⟨356, true, (17027/100000)⟩, ⟨346, true, (94709/500000)⟩, ⟨358, true, (57657/500000)⟩, ⟨236, true, (2142/15625)⟩, ⟨38, true, (25659/250000)⟩, ⟨15, true, (139533/1000000)⟩, ⟨589, true, (396993/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 112, [21, 100, 109, 15, 84], ⟨245, true, (98809/500000)⟩⟩, ⟨.polynomial 11, [7, 8, 25, 90, 65], ⟨59, true, (152067/1000000)⟩⟩, ⟨.polynomial 113, [109, 46, 26, 39, 44], ⟨578, true, (2794/15625)⟩⟩, ⟨.polynomial 12, [113, 26, 23, 56, 79], ⟨13, true, (118203/500000)⟩⟩, ⟨.polynomial 87, [0, 94, 24, 33, 74], ⟨17, true, (171999/1000000)⟩⟩, ⟨.polynomial 89, [58, 14, 108, 103, 75], ⟨126, true, (236623/1000000)⟩⟩, ⟨.polynomial 13, [59, 96, 109, 35, 76], ⟨127, true, (141451/500000)⟩⟩, ⟨.polynomial 14, [29, 97, 36, 101, 77], ⟨157, true, (127569/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (127569/1000000)⟩, ⟨127, true, (141451/500000)⟩, ⟨126, true, (236623/1000000)⟩, ⟨17, true, (171999/1000000)⟩, ⟨13, true, (118203/500000)⟩, ⟨578, true, (2794/15625)⟩, ⟨59, true, (152067/1000000)⟩, ⟨245, true, (98809/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 114, [46, 104, 113, 9, 27], ⟨36, true, (24359/200000)⟩⟩, ⟨.polynomial 91, [62, 33, 106, 30, 113, 15, 93], ⟨128, true, (473649/1000000)⟩⟩, ⟨.polynomial 92, [47, 15, 38, 34, 69, 115, 56], ⟨356, true, (6971/40000)⟩⟩, ⟨.polynomial 22, [109, 71, 39, 114, 40, 113, 90], ⟨167, true, (85031/500000)⟩⟩, ⟨.polynomial 23, [110, 67, 107, 115, 22, 114, 91], ⟨169, true, (25461/125000)⟩⟩, ⟨.polynomial 93, [34, 42, 114, 9, 120, 66, 82], ⟨27, true, (232807/1000000)⟩⟩, ⟨.polynomial 27, [52, 24, 22, 10, 12, 112, 83], ⟨69, true, (272593/1000000)⟩⟩, ⟨.polynomial 94, [14, 113, 56, 68, 117, 37, 85], ⟨256, true, (4899/31250)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (4899/31250)⟩, ⟨69, true, (272593/1000000)⟩, ⟨27, true, (232807/1000000)⟩, ⟨169, true, (25461/125000)⟩, ⟨167, true, (85031/500000)⟩, ⟨356, true, (6971/40000)⟩, ⟨128, true, (473649/1000000)⟩, ⟨36, true, (24359/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 95, [15, 45, 109, 69, 117, 39, 85], ⟨247, true, (50913/250000)⟩⟩, ⟨.polynomial 115, [119, 46, 53, 70, 0, 115, 87], ⟨267, true, (61293/500000)⟩⟩, ⟨.polynomial 97, [2, 28, 26, 71, 30, 116, 87], ⟨269, true, (264659/1000000)⟩⟩, ⟨.polynomial 28, [57, 49, 124, 78, 43, 47, 82], ⟨568, true, (118879/500000)⟩⟩, ⟨.polynomial 31, [131, 61, 45, 122, 41, 22, 98], ⟨46, true, (3207/15625)⟩⟩, ⟨.polynomial 99, [110, 47, 31, 114, 32, 111, 90], ⟨479, true, (114193/1000000)⟩⟩, ⟨.polynomial 116, [38, 14, 45, 123, 75, 115, 98], ⟨357, true, (90169/500000)⟩⟩, ⟨.polynomial 100, [134, 3, 38, 128, 44, 119, 107], ⟨268, true, (114653/1000000)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (114653/1000000)⟩, ⟨357, true, (90169/500000)⟩, ⟨479, true, (114193/1000000)⟩, ⟨46, true, (3207/15625)⟩, ⟨568, true, (118879/500000)⟩, ⟨269, true, (264659/1000000)⟩, ⟨267, true, (61293/500000)⟩, ⟨247, true, (50913/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨268, true, (114653/1000000)⟩, ⟨357, true, (90169/500000)⟩, ⟨479, true, (114193/1000000)⟩, ⟨46, true, (3207/15625)⟩, ⟨568, true, (118879/500000)⟩, ⟨269, true, (264659/1000000)⟩, ⟨267, true, (61293/500000)⟩, ⟨247, true, (50913/250000)⟩, ⟨256, true, (4899/31250)⟩, ⟨69, true, (272593/1000000)⟩, ⟨27, true, (232807/1000000)⟩, ⟨169, true, (25461/125000)⟩, ⟨167, true, (85031/500000)⟩, ⟨356, true, (6971/40000)⟩, ⟨128, true, (473649/1000000)⟩, ⟨36, true, (24359/200000)⟩, ⟨157, true, (127569/1000000)⟩, ⟨127, true, (141451/500000)⟩, ⟨126, true, (236623/1000000)⟩, ⟨17, true, (171999/1000000)⟩, ⟨13, true, (118203/500000)⟩, ⟨578, true, (2794/15625)⟩, ⟨45, false, (23193/40000)⟩, ⟨346, true, (94709/500000)⟩, ⟨358, true, (57657/500000)⟩, ⟨236, true, (2142/15625)⟩, ⟨38, true, (25659/250000)⟩, ⟨139, true, (388933/1000000)⟩, ⟨248, true, (380383/1000000)⟩, ⟨78, true, (385939/1000000)⟩, ⟨135, true, (716281/1000000)⟩, ⟨134, true, (751381/1000000)⟩, ⟨58, true, (745697/1000000)⟩, ⟨347, true, (60343/250000)⟩, ⟨367, true, (104969/1000000)⟩, ⟨378, true, (27237/200000)⟩, ⟨468, true, (2281/12500)⟩, ⟨579, true, (64823/500000)⟩, ⟨467, true, (69781/500000)⟩, ⟨567, true, (52231/500000)⟩, ⟨56, true, (370543/1000000)⟩, ⟨678, true, (26877/200000)⟩, ⟨67, true, (79277/500000)⟩, ⟨179, true, (122789/1000000)⟩, ⟨478, true, (180949/1000000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 34, 37, 41, 46, 47, 48, 50, 52, 54, 55, 58, 60, 61, 62, 63, 64, 69, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [30, 67, 69, 35, 27, 21, 49], ⟨178, true, (12353/62500)⟩⟩, ⟨.polynomial 102, [84, 68, 15, 3, 29, 44, 48], ⟨279, true, (20529/100000)⟩⟩, ⟨.polynomial 38, [33, 69, 79, 4, 81, 45, 49], ⟨379, true, (75139/500000)⟩⟩, ⟨.polynomial 41, [13, 90, 84], ⟨25, true, (418807/1000000)⟩⟩, ⟨.polynomial 117, [68, 91, 5], ⟨37, false, (603157/1000000)⟩⟩, ⟨.polynomial 42, [20, 47, 39], ⟨37, true, (192659/500000)⟩⟩, ⟨.polynomial 43, [94, 25, 76], ⟨14, true, (357999/1000000)⟩⟩, ⟨.polynomial 44, [10, 92, 43], ⟨48, true, (60091/125000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (60091/125000)⟩, ⟨14, true, (357999/1000000)⟩, ⟨37, true, (192659/500000)⟩, ⟨37, false, (603157/1000000)⟩, ⟨25, true, (418807/1000000)⟩, ⟨379, true, (75139/500000)⟩, ⟨279, true, (20529/100000)⟩, ⟨178, true, (12353/62500)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 118, [69, 93, 12], ⟨56, false, (545737/1000000)⟩⟩, ⟨.polynomial 49, [34, 91, 32], ⟨234, true, (209753/500000)⟩⟩, ⟨.polynomial 103, [35, 16, 44], ⟨237, true, (364643/1000000)⟩⟩, ⟨.polynomial 119, [18, 28, 81], ⟨124, true, (289777/500000)⟩⟩, ⟨.polynomial 51, [94, 12, 48], ⟨248, true, (390133/1000000)⟩⟩, ⟨.polynomial 53, [21, 13, 17], ⟨258, true, (509179/1000000)⟩⟩, ⟨.polynomial 55, [20, 14, 55], ⟨278, true, (46453/125000)⟩⟩, ⟨.polynomial 120, [66, 38, 93], ⟨146, false, (594077/1000000)⟩⟩]
def state35 : List Endpoint := [⟨146, false, (594077/1000000)⟩, ⟨278, true, (46453/125000)⟩, ⟨258, true, (509179/1000000)⟩, ⟨248, true, (390133/1000000)⟩, ⟨124, true, (289777/500000)⟩, ⟨237, true, (364643/1000000)⟩, ⟨234, true, (209753/500000)⟩, ⟨56, false, (545737/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [17, 13, 53], ⟨359, true, (230131/500000)⟩⟩, ⟨.polynomial 58, [95, 51, 29], ⟨137, true, (368031/1000000)⟩⟩, ⟨.polynomial 59, [96, 93, 29], ⟨139, true, (48711/125000)⟩⟩, ⟨.polynomial 60, [89, 57, 31], ⟨146, true, (6291/15625)⟩⟩, ⟨.polynomial 61, [90, 64, 19], ⟨148, true, (471597/1000000)⟩⟩, ⟨.polynomial 62, [65, 23, 88], ⟨489, true, (194071/500000)⟩⟩, ⟨.polynomial 121, [15, 44], ⟨15, true, (155089/1000000)⟩⟩, ⟨.polynomial 67, [13], ⟨123, true, (209753/500000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (209753/500000)⟩, ⟨15, true, (155089/1000000)⟩, ⟨489, true, (194071/500000)⟩, ⟨148, true, (471597/1000000)⟩, ⟨146, true, (6291/15625)⟩, ⟨139, true, (48711/125000)⟩, ⟨137, true, (368031/1000000)⟩, ⟨359, true, (230131/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 104, [55], ⟨145, false, (248619/1000000)⟩⟩, ⟨.polynomial 68, [55], ⟨345, false, (283719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [92, 107, 113, 36, 46, 2, 76], ⟨137, false, (526511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [93, 108, 114, 37, 19, 14, 99], ⟨478, true, (192501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [94, 109, 115, 38, 60, 14], ⟨578, true, (182317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 42, 69, 44, 115, 10, 98], ⟨169, true, (109213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [94, 31, 117, 24, 56, 91], ⟨78, false, (296133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 32, 118, 25, 117, 12, 100], ⟨179, true, (124479/1000000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (124479/1000000)⟩, ⟨78, false, (296133/500000)⟩, ⟨169, true, (109213/500000)⟩, ⟨578, true, (182317/1000000)⟩, ⟨478, true, (192501/1000000)⟩, ⟨137, false, (526511/1000000)⟩, ⟨345, false, (283719/1000000)⟩, ⟨145, false, (248619/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [27, 66, 74, 47, 64, 56, 3], ⟨568, true, (238551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [96, 108, 42, 48, 62, 68, 100], ⟨678, true, (28057/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [25, 73, 76, 121, 66, 1], ⟨578, true, (183389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [96, 2, 120, 75, 96], ⟨56, false, (34059/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 2, 121, 78, 125, 109, 108], ⟨456, true, (4283/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [97, 60, 119, 62, 47, 31, 125], ⟨67, true, (34863/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [96, 113, 43, 63, 25, 117, 16], ⟨468, true, (183431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [97, 114, 44, 64, 24, 74, 106], ⟨678, true, (14259/100000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (14259/100000)⟩, ⟨468, true, (183431/1000000)⟩, ⟨67, true, (34863/200000)⟩, ⟨456, true, (4283/31250)⟩, ⟨56, false, (34059/62500)⟩, ⟨578, true, (183389/1000000)⟩, ⟨678, true, (28057/200000)⟩, ⟨568, true, (238551/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨678, true, (14259/100000)⟩, ⟨468, true, (183431/1000000)⟩, ⟨67, true, (34863/200000)⟩, ⟨456, true, (4283/31250)⟩, ⟨56, false, (34059/62500)⟩, ⟨578, true, (183389/1000000)⟩, ⟨568, true, (238551/1000000)⟩, ⟨179, true, (124479/1000000)⟩, ⟨78, false, (296133/500000)⟩, ⟨169, true, (109213/500000)⟩, ⟨478, true, (192501/1000000)⟩, ⟨137, false, (526511/1000000)⟩, ⟨345, false, (283719/1000000)⟩, ⟨145, false, (248619/1000000)⟩, ⟨123, true, (209753/500000)⟩, ⟨15, true, (155089/1000000)⟩, ⟨489, true, (194071/500000)⟩, ⟨148, true, (471597/1000000)⟩, ⟨146, true, (6291/15625)⟩, ⟨139, true, (48711/125000)⟩, ⟨137, true, (368031/1000000)⟩, ⟨359, true, (230131/500000)⟩, ⟨146, false, (594077/1000000)⟩, ⟨124, true, (289777/500000)⟩, ⟨237, true, (364643/1000000)⟩, ⟨14, true, (357999/1000000)⟩, ⟨37, false, (603157/1000000)⟩, ⟨25, true, (418807/1000000)⟩, ⟨379, true, (75139/500000)⟩, ⟨279, true, (20529/100000)⟩, ⟨268, true, (114653/1000000)⟩, ⟨357, true, (90169/500000)⟩, ⟨479, true, (114193/1000000)⟩, ⟨267, true, (61293/500000)⟩, ⟨247, true, (50913/250000)⟩, ⟨256, true, (4899/31250)⟩, ⟨167, true, (85031/500000)⟩, ⟨157, true, (127569/1000000)⟩, ⟨127, true, (141451/500000)⟩, ⟨126, true, (236623/1000000)⟩, ⟨13, true, (118203/500000)⟩, ⟨38, true, (25659/250000)⟩, ⟨135, true, (716281/1000000)⟩, ⟨134, true, (751381/1000000)⟩, ⟨58, true, (745697/1000000)⟩, ⟨347, true, (60343/250000)⟩, ⟨367, true, (104969/1000000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 33, 35, 36, 37, 38, 40, 41, 42, 46, 47, 48, 52, 56, 57, 58, 60, 66, 70, 71, 72, 73, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 1, 30, 84, 27, 90, 44], ⟨56, true, (383619/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 2, 31, 85, 84, 76, 6], ⟨567, true, (13217/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 39, 40, 85, 86, 5, 20], ⟨467, true, (2243/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [58, 73, 33, 42, 32, 10, 72], ⟨679, true, (2753/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 76, 24, 49, 44, 29], ⟨17, true, (175403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 77, 25, 50, 19, 28], ⟨127, true, (14393/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 78, 26, 51, 48, 82], ⟨157, true, (127859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 79, 27, 52, 28, 80, 78], ⟨579, true, (2062/15625)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (2062/15625)⟩, ⟨157, true, (127859/1000000)⟩, ⟨127, true, (14393/50000)⟩, ⟨17, true, (175403/1000000)⟩, ⟨679, true, (2753/25000)⟩, ⟨467, true, (2243/15625)⟩, ⟨567, true, (13217/125000)⟩, ⟨56, true, (383619/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [60, 1, 28, 39, 60], ⟨157, false, (164063/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [20, 45, 55, 89, 23, 33], ⟨236, true, (37011/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [21, 46, 56, 90, 53, 55], ⟨346, true, (38487/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [22, 47, 57, 91, 53, 42], ⟨356, true, (2729/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [23, 48, 58, 92, 64, 3], ⟨156, false, (60489/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 22, 90, 93, 94, 30, 29], ⟨468, true, (95773/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [36, 50, 11, 86, 95, 93, 92], ⟨378, true, (17243/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [63, 84, 47, 25, 58, 94, 34], ⟨137, true, (186909/500000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (186909/500000)⟩, ⟨378, true, (17243/125000)⟩, ⟨468, true, (95773/500000)⟩, ⟨156, false, (60489/100000)⟩, ⟨356, true, (2729/15625)⟩, ⟨346, true, (38487/200000)⟩, ⟨236, true, (37011/250000)⟩, ⟨157, false, (164063/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [64, 85, 48, 26, 5, 94, 93], ⟨367, true, (2661/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 53, 15, 10, 99, 60, 6], ⟨347, true, (247829/1000000)⟩⟩, ⟨.polynomial 69, [1, 16], ⟨35, true, (359513/500000)⟩⟩, ⟨.polynomial 70, [17, 19], ⟨58, true, (94397/125000)⟩⟩, ⟨.polynomial 71, [3, 17], ⟨134, true, (378421/500000)⟩⟩, ⟨.polynomial 72, [4, 19], ⟨135, true, (359513/500000)⟩⟩, ⟨.polynomial 74, [111, 17, 94], ⟨14, true, (361403/1000000)⟩⟩, ⟨.polynomial 105, [86, 22, 109], ⟨568, false, (99969/250000)⟩⟩]
def state41 : List Endpoint := [⟨568, false, (99969/250000)⟩, ⟨14, true, (361403/1000000)⟩, ⟨135, true, (359513/500000)⟩, ⟨134, true, (378421/500000)⟩, ⟨58, true, (94397/125000)⟩, ⟨35, true, (359513/500000)⟩, ⟨347, true, (247829/1000000)⟩, ⟨367, true, (2661/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 106, [26, 110, 24], ⟨78, true, (81981/200000)⟩⟩, ⟨.polynomial 107, [15, 109, 14], ⟨234, true, (433479/1000000)⟩⟩, ⟨.polynomial 76, [16, 61, 14], ⟨235, true, (119867/250000)⟩⟩, ⟨.polynomial 108, [17, 60, 10], ⟨237, true, (37707/100000)⟩⟩, ⟨.polynomial 122, [62, 22, 100], ⟨124, true, (9133/15625)⟩⟩, ⟨.polynomial 77, [113, 59, 15], ⟨248, true, (399199/1000000)⟩⟩, ⟨.polynomial 79, [113, 59, 22], ⟨259, true, (215129/500000)⟩⟩, ⟨.polynomial 80, [62, 59, 23], ⟨359, true, (57823/125000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (57823/125000)⟩, ⟨259, true, (215129/500000)⟩, ⟨248, true, (399199/1000000)⟩, ⟨124, true, (9133/15625)⟩, ⟨237, true, (37707/100000)⟩, ⟨235, true, (119867/250000)⟩, ⟨234, true, (433479/1000000)⟩, ⟨78, true, (81981/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨359, true, (57823/125000)⟩, ⟨259, true, (215129/500000)⟩, ⟨248, true, (399199/1000000)⟩, ⟨124, true, (9133/15625)⟩, ⟨237, true, (37707/100000)⟩, ⟨235, true, (119867/250000)⟩, ⟨234, true, (433479/1000000)⟩, ⟨78, true, (81981/200000)⟩, ⟨568, false, (99969/250000)⟩, ⟨14, true, (361403/1000000)⟩, ⟨135, true, (359513/500000)⟩, ⟨134, true, (378421/500000)⟩, ⟨58, true, (94397/125000)⟩, ⟨35, true, (359513/500000)⟩, ⟨347, true, (247829/1000000)⟩, ⟨367, true, (2661/25000)⟩, ⟨137, true, (186909/500000)⟩, ⟨378, true, (17243/125000)⟩, ⟨468, true, (95773/500000)⟩, ⟨579, true, (2062/15625)⟩, ⟨679, true, (2753/25000)⟩, ⟨467, true, (2243/15625)⟩, ⟨567, true, (13217/125000)⟩, ⟨56, true, (383619/1000000)⟩, ⟨678, true, (14259/100000)⟩, ⟨67, true, (34863/200000)⟩, ⟨456, true, (4283/31250)⟩, ⟨56, false, (34059/62500)⟩, ⟨578, true, (183389/1000000)⟩, ⟨568, true, (238551/1000000)⟩, ⟨179, true, (124479/1000000)⟩, ⟨78, false, (296133/500000)⟩, ⟨169, true, (109213/500000)⟩, ⟨478, true, (192501/1000000)⟩, ⟨137, false, (526511/1000000)⟩, ⟨345, false, (283719/1000000)⟩, ⟨145, false, (248619/1000000)⟩, ⟨123, true, (209753/500000)⟩, ⟨15, true, (155089/1000000)⟩, ⟨37, false, (603157/1000000)⟩, ⟨25, true, (418807/1000000)⟩, ⟨357, true, (90169/500000)⟩, ⟨247, true, (50913/250000)⟩, ⟨167, true, (85031/500000)⟩, ⟨38, true, (25659/250000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 58, 59, 63, 66, 68, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 81, [78, 75, 32], ⟨139, true, (202213/500000)⟩⟩, ⟨.polynomial 82, [71, 22, 44], ⟨146, true, (203307/500000)⟩⟩, ⟨.polynomial 84, [24, 21, 22], ⟨569, true, (21739/62500)⟩⟩, ⟨.polynomial 85, [31, 22, 70], ⟨589, true, (408357/1000000)⟩⟩, ⟨.polynomial 2, [94, 16, 44, 48, 68], ⟨28, true, (129169/1000000)⟩⟩, ⟨.polynomial 109, [42, 20, 9, 83, 39], ⟨236, true, (151411/1000000)⟩⟩, ⟨.polynomial 6, [86, 83, 85, 16, 57], ⟨358, true, (23121/200000)⟩⟩, ⟨.polynomial 86, [18, 22, 21, 85, 41], ⟨346, true, (196779/1000000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (196779/1000000)⟩, ⟨358, true, (23121/200000)⟩, ⟨236, true, (151411/1000000)⟩, ⟨28, true, (129169/1000000)⟩, ⟨589, true, (408357/1000000)⟩, ⟨569, true, (21739/62500)⟩, ⟨146, true, (203307/500000)⟩, ⟨139, true, (202213/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 110, [18, 23, 49, 86, 42], ⟨356, true, (44303/250000)⟩⟩, ⟨.polynomial 111, [74, 45, 71, 44, 20], ⟨45, false, (277791/500000)⟩⟩, ⟨.polynomial 112, [50, 90, 98, 15, 74], ⟨245, true, (105817/500000)⟩⟩, ⟨.polynomial 11, [49, 7, 23, 80, 56], ⟨59, true, (81409/500000)⟩⟩, ⟨.polynomial 113, [98, 41, 24, 34, 39], ⟨578, true, (93619/500000)⟩⟩, ⟨.polynomial 12, [102, 24, 22, 50, 70], ⟨13, true, (126639/500000)⟩⟩, ⟨.polynomial 87, [0, 84, 23, 30, 65], ⟨17, true, (181009/1000000)⟩⟩, ⟨.polynomial 89, [52, 13, 18, 93, 66], ⟨126, true, (32079/125000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (32079/125000)⟩, ⟨17, true, (181009/1000000)⟩, ⟨13, true, (126639/500000)⟩, ⟨578, true, (93619/500000)⟩, ⟨59, true, (81409/500000)⟩, ⟨245, true, (105817/500000)⟩, ⟨45, false, (277791/500000)⟩, ⟨356, true, (44303/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 13, [53, 86, 19, 32, 67], ⟨127, true, (293801/1000000)⟩⟩, ⟨.polynomial 14, [27, 87, 33, 91, 68], ⟨157, true, (64483/500000)⟩⟩, ⟨.polynomial 114, [41, 94, 102, 9, 26], ⟨36, true, (130433/1000000)⟩⟩, ⟨.polynomial 123, [14, 12, 31, 102, 73], ⟨38, true, (51909/500000)⟩⟩, ⟨.polynomial 91, [57, 32, 97, 60, 103, 58, 84], ⟨128, true, (63901/125000)⟩⟩, ⟨.polynomial 92, [43, 1, 36, 33, 62, 105, 52], ⟨356, true, (182569/1000000)⟩⟩, ⟨.polynomial 22, [100, 64, 37, 25, 38, 104, 82], ⟨167, true, (175639/1000000)⟩⟩, ⟨.polynomial 93, [63, 39, 104, 9, 109, 60, 73], ⟨27, true, (250003/1000000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (250003/1000000)⟩, ⟨167, true, (175639/1000000)⟩, ⟨356, true, (182569/1000000)⟩, ⟨128, true, (63901/125000)⟩, ⟨38, true, (51909/500000)⟩, ⟨36, true, (130433/1000000)⟩, ⟨157, true, (64483/500000)⟩, ⟨127, true, (293801/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [47, 23, 21, 10, 12, 102, 74], ⟨69, true, (36849/125000)⟩⟩, ⟨.polynomial 94, [14, 103, 51, 62, 107, 35, 76], ⟨256, true, (20543/125000)⟩⟩, ⟨.polynomial 95, [15, 42, 99, 63, 107, 37, 76], ⟨247, true, (53769/250000)⟩⟩, ⟨.polynomial 115, [109, 43, 48, 64, 0, 105, 78], ⟨267, true, (13119/100000)⟩⟩, ⟨.polynomial 97, [2, 27, 25, 65, 29, 106, 78], ⟨269, true, (287957/1000000)⟩⟩, ⟨.polynomial 28, [52, 46, 113, 70, 41, 44, 68], ⟨568, true, (31101/125000)⟩⟩, ⟨.polynomial 31, [120, 56, 43, 112, 70, 22, 89], ⟨46, true, (10759/50000)⟩⟩, ⟨.polynomial 99, [100, 45, 30, 104, 31, 101, 81], ⟨479, true, (118289/1000000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (118289/1000000)⟩, ⟨46, true, (10759/50000)⟩, ⟨568, true, (31101/125000)⟩, ⟨269, true, (287957/1000000)⟩, ⟨267, true, (13119/100000)⟩, ⟨247, true, (53769/250000)⟩, ⟨256, true, (20543/125000)⟩, ⟨69, true, (36849/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 116, [38, 14, 43, 113, 69, 105, 89], ⟨357, true, (188597/1000000)⟩⟩, ⟨.polynomial 100, [123, 3, 38, 117, 73, 109, 97], ⟨268, true, (12171/100000)⟩⟩, ⟨.polynomial 37, [44, 101, 103, 51, 33, 21, 83], ⟨178, true, (206407/1000000)⟩⟩, ⟨.polynomial 102, [38, 102, 14, 3, 37, 65, 82], ⟨279, true, (218491/1000000)⟩⟩, ⟨.polynomial 38, [47, 103, 113, 4, 115, 66, 83], ⟨379, true, (152679/1000000)⟩⟩, ⟨.polynomial 41, [13, 123, 118], ⟨25, true, (436003/1000000)⟩⟩, ⟨.polynomial 117, [102, 124, 5], ⟨37, false, (297449/500000)⟩⟩, ⟨.polynomial 42, [20, 64, 54], ⟨37, true, (102797/250000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (102797/250000)⟩, ⟨37, false, (297449/500000)⟩, ⟨25, true, (436003/1000000)⟩, ⟨379, true, (152679/1000000)⟩, ⟨279, true, (218491/1000000)⟩, ⟨178, true, (206407/1000000)⟩, ⟨268, true, (12171/100000)⟩, ⟨357, true, (188597/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨37, true, (102797/250000)⟩, ⟨37, false, (297449/500000)⟩, ⟨25, true, (436003/1000000)⟩, ⟨379, true, (152679/1000000)⟩, ⟨279, true, (218491/1000000)⟩, ⟨178, true, (206407/1000000)⟩, ⟨268, true, (12171/100000)⟩, ⟨357, true, (188597/1000000)⟩, ⟨479, true, (118289/1000000)⟩, ⟨46, true, (10759/50000)⟩, ⟨568, true, (31101/125000)⟩, ⟨269, true, (287957/1000000)⟩, ⟨267, true, (13119/100000)⟩, ⟨247, true, (53769/250000)⟩, ⟨256, true, (20543/125000)⟩, ⟨69, true, (36849/125000)⟩, ⟨27, true, (250003/1000000)⟩, ⟨167, true, (175639/1000000)⟩, ⟨356, true, (182569/1000000)⟩, ⟨38, true, (51909/500000)⟩, ⟨36, true, (130433/1000000)⟩, ⟨157, true, (64483/500000)⟩, ⟨127, true, (293801/1000000)⟩, ⟨126, true, (32079/125000)⟩, ⟨17, true, (181009/1000000)⟩, ⟨13, true, (126639/500000)⟩, ⟨45, false, (277791/500000)⟩, ⟨346, true, (196779/1000000)⟩, ⟨236, true, (151411/1000000)⟩, ⟨569, true, (21739/62500)⟩, ⟨139, true, (202213/500000)⟩, ⟨78, true, (81981/200000)⟩, ⟨135, true, (359513/500000)⟩, ⟨134, true, (378421/500000)⟩, ⟨58, true, (94397/125000)⟩, ⟨347, true, (247829/1000000)⟩, ⟨367, true, (2661/25000)⟩, ⟨378, true, (17243/125000)⟩, ⟨468, true, (95773/500000)⟩, ⟨467, true, (2243/15625)⟩, ⟨567, true, (13217/125000)⟩, ⟨56, true, (383619/1000000)⟩, ⟨678, true, (14259/100000)⟩, ⟨67, true, (34863/200000)⟩, ⟨478, true, (192501/1000000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 30, 32, 34, 37, 39, 47, 50, 51, 52, 54, 55, 57, 58, 61, 62, 63, 64, 65, 73, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [86, 24, 69], ⟨14, true, (367009/1000000)⟩⟩, ⟨.polynomial 44, [10, 84, 39], ⟨48, true, (249863/500000)⟩⟩, ⟨.polynomial 118, [62, 85, 12], ⟨56, false, (534687/1000000)⟩⟩, ⟨.polynomial 49, [31, 84, 30], ⟨234, true, (44119/100000)⟩⟩, ⟨.polynomial 103, [32, 16, 40], ⟨237, true, (389041/1000000)⟩⟩, ⟨.polynomial 119, [18, 27, 74], ⟨124, true, (601877/1000000)⟩⟩, ⟨.polynomial 51, [87, 12, 44], ⟨248, true, (25391/62500)⟩⟩, ⟨.polynomial 55, [19, 13, 49], ⟨278, true, (39549/100000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (39549/100000)⟩, ⟨248, true, (25391/62500)⟩, ⟨124, true, (601877/1000000)⟩, ⟨237, true, (389041/1000000)⟩, ⟨234, true, (44119/100000)⟩, ⟨56, false, (534687/1000000)⟩, ⟨48, true, (249863/500000)⟩, ⟨14, true, (367009/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 58, [85, 44, 25], ⟨137, true, (375079/1000000)⟩⟩, ⟨.polynomial 60, [78, 48, 26], ⟨146, true, (412191/1000000)⟩⟩, ⟨.polynomial 61, [79, 54, 15], ⟨148, true, (122977/250000)⟩⟩, ⟨.polynomial 62, [55, 19, 77], ⟨489, true, (40379/100000)⟩⟩, ⟨.polynomial 121, [11, 38], ⟨15, true, (167689/1000000)⟩⟩, ⟨.polynomial 67, [9], ⟨123, true, (44119/100000)⟩⟩, ⟨.polynomial 104, [47], ⟨145, false, (121579/500000)⟩⟩, ⟨.polynomial 68, [47], ⟨345, false, (140487/500000)⟩⟩]
def state49 : List Endpoint := [⟨345, false, (140487/500000)⟩, ⟨145, false, (121579/500000)⟩, ⟨123, true, (44119/100000)⟩, ⟨15, true, (167689/1000000)⟩, ⟨489, true, (40379/100000)⟩, ⟨148, true, (122977/250000)⟩, ⟨146, true, (412191/1000000)⟩, ⟨137, true, (375079/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 96, 101, 32, 41, 2, 65], ⟨137, false, (52091/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 97, 102, 33, 15, 10, 88], ⟨478, true, (49401/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 36, 59, 38, 102, 48, 86], ⟨169, true, (229303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [82, 26, 104, 19, 38, 79], ⟨78, false, (291941/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 27, 105, 20, 104, 50, 88], ⟨179, true, (126043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 95, 36, 41, 52, 58, 87], ⟨678, true, (144777/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [19, 62, 65, 107, 56, 32], ⟨578, true, (96307/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [3, 1, 106, 66, 110, 95, 94], ⟨456, true, (139119/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (139119/1000000)⟩, ⟨578, true, (96307/500000)⟩, ⟨678, true, (144777/1000000)⟩, ⟨179, true, (126043/1000000)⟩, ⟨78, false, (291941/500000)⟩, ⟨169, true, (229303/1000000)⟩, ⟨478, true, (49401/250000)⟩, ⟨137, false, (52091/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [83, 51, 105, 52, 40, 24, 110], ⟨67, true, (184647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [82, 99, 36, 53, 18, 103, 13], ⟨468, true, (194183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [83, 100, 37, 54, 18, 63, 92], ⟨678, true, (147547/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [82, 1, 33, 108, 29, 114, 61], ⟨56, true, (98073/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [83, 2, 34, 109, 108, 100, 5], ⟨567, true, (26759/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [83, 50, 51, 109, 110, 5, 19], ⟨467, true, (145973/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 97, 36, 53, 34, 9, 96], ⟨679, true, (112119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [81, 100, 22, 66, 56, 30], ⟨17, true, (22991/125000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (22991/125000)⟩, ⟨679, true, (112119/1000000)⟩, ⟨467, true, (145973/1000000)⟩, ⟨567, true, (26759/250000)⟩, ⟨56, true, (98073/250000)⟩, ⟨678, true, (147547/1000000)⟩, ⟨468, true, (194183/1000000)⟩, ⟨67, true, (184647/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨17, true, (22991/125000)⟩, ⟨679, true, (112119/1000000)⟩, ⟨467, true, (145973/1000000)⟩, ⟨567, true, (26759/250000)⟩, ⟨56, true, (98073/250000)⟩, ⟨678, true, (147547/1000000)⟩, ⟨67, true, (184647/1000000)⟩, ⟨456, true, (139119/1000000)⟩, ⟨578, true, (96307/500000)⟩, ⟨179, true, (126043/1000000)⟩, ⟨78, false, (291941/500000)⟩, ⟨169, true, (229303/1000000)⟩, ⟨478, true, (49401/250000)⟩, ⟨137, false, (52091/100000)⟩, ⟨345, false, (140487/500000)⟩, ⟨145, false, (121579/500000)⟩, ⟨123, true, (44119/100000)⟩, ⟨15, true, (167689/1000000)⟩, ⟨489, true, (40379/100000)⟩, ⟨148, true, (122977/250000)⟩, ⟨137, true, (375079/1000000)⟩, ⟨124, true, (601877/1000000)⟩, ⟨237, true, (389041/1000000)⟩, ⟨37, false, (297449/500000)⟩, ⟨25, true, (436003/1000000)⟩, ⟨379, true, (152679/1000000)⟩, ⟨279, true, (218491/1000000)⟩, ⟨357, true, (188597/1000000)⟩, ⟨479, true, (118289/1000000)⟩, ⟨267, true, (13119/100000)⟩, ⟨247, true, (53769/250000)⟩, ⟨256, true, (20543/125000)⟩, ⟨167, true, (175639/1000000)⟩, ⟨356, true, (182569/1000000)⟩, ⟨38, true, (51909/500000)⟩, ⟨569, true, (21739/62500)⟩, ⟨139, true, (202213/500000)⟩, ⟨135, true, (359513/500000)⟩, ⟨134, true, (378421/500000)⟩, ⟨347, true, (247829/1000000)⟩, ⟨367, true, (2661/25000)⟩, ⟨158, false, (25840398201/31500500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52416653353/63001000000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 33, 34, 35, 36, 39, 40, 44, 45, 46, 49, 50, 51, 61, 62, 64, 65, 67, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [46, 65, 20, 39, 16, 21], ⟨127, true, (152187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [47, 66, 21, 40, 47], ⟨147, false, (253587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [48, 67, 22, 41, 39, 71], ⟨157, true, (129143/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [48, 0, 23, 30, 48], ⟨157, false, (312819/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [17, 36, 44, 77, 20, 26], ⟨236, true, (159607/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [18, 37, 45, 78, 43, 44], ⟨346, true, (99447/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [19, 38, 46, 79, 52, 4], ⟨146, false, (293093/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [20, 39, 47, 80, 52, 3], ⟨156, false, (596761/1000000)⟩⟩]
def state52 : List Endpoint := [⟨156, false, (596761/1000000)⟩, ⟨146, false, (293093/500000)⟩, ⟨346, true, (99447/500000)⟩, ⟨236, true, (159607/1000000)⟩, ⟨157, false, (312819/1000000)⟩, ⟨157, true, (129143/1000000)⟩, ⟨147, false, (253587/1000000)⟩, ⟨127, true, (152187/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 19, 78, 81, 82, 27, 26], ⟨468, true, (98403/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 41, 11, 74, 83, 81, 80], ⟨378, true, (69659/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 42, 12, 75, 76, 74, 45], ⟨579, true, (33357/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 73, 39, 23, 49, 83, 47], ⟨137, true, (37961/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 74, 40, 24, 6, 83, 82], ⟨367, true, (107313/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 45, 16, 10, 88, 51, 7], ⟨347, true, (31677/125000)⟩⟩, ⟨.polynomial 69, [1, 17], ⟨35, true, (721199/1000000)⟩⟩, ⟨.polynomial 70, [18, 20], ⟨58, true, (761433/1000000)⟩⟩]
def state53 : List Endpoint := [⟨58, true, (761433/1000000)⟩, ⟨35, true, (721199/1000000)⟩, ⟨347, true, (31677/125000)⟩, ⟨367, true, (107313/1000000)⟩, ⟨137, true, (37961/100000)⟩, ⟨579, true, (33357/250000)⟩, ⟨378, true, (69659/500000)⟩, ⟨468, true, (98403/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [3, 18], ⟨134, true, (95017/125000)⟩⟩, ⟨.polynomial 72, [4, 20], ⟨135, true, (721199/1000000)⟩⟩, ⟨.polynomial 74, [100, 18, 83], ⟨14, true, (46241/125000)⟩⟩, ⟨.polynomial 105, [75, 23, 98], ⟨568, false, (391203/1000000)⟩⟩, ⟨.polynomial 106, [26, 99, 25], ⟨78, true, (212597/500000)⟩⟩, ⟨.polynomial 107, [16, 98, 15], ⟨234, true, (451501/1000000)⟩⟩, ⟨.polynomial 76, [17, 53, 55], ⟨235, true, (12663/25000)⟩⟩, ⟨.polynomial 108, [18, 52, 10], ⟨237, true, (39811/100000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (39811/100000)⟩, ⟨235, true, (12663/25000)⟩, ⟨234, true, (451501/1000000)⟩, ⟨78, true, (212597/500000)⟩, ⟨568, false, (391203/1000000)⟩, ⟨14, true, (46241/125000)⟩, ⟨135, true, (721199/1000000)⟩, ⟨134, true, (95017/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 122, [54, 23, 89], ⟨124, true, (12249/20000)⟩⟩, ⟨.polynomial 79, [101, 51, 14], ⟨259, true, (444919/1000000)⟩⟩, ⟨.polynomial 1, [72, 14, 91], ⟨347, false, (80777/200000)⟩⟩, ⟨.polynomial 80, [54, 52, 16], ⟨359, true, (29669/62500)⟩⟩, ⟨.polynomial 81, [101, 98, 39], ⟨139, true, (415303/1000000)⟩⟩, ⟨.polynomial 84, [32, 18, 30], ⟨569, true, (352583/1000000)⟩⟩, ⟨.polynomial 85, [38, 19, 92], ⟨589, true, (209521/500000)⟩⟩, ⟨.polynomial 2, [116, 15, 55, 65, 90], ⟨28, true, (66217/500000)⟩⟩]
def state55 : List Endpoint := [⟨28, true, (66217/500000)⟩, ⟨589, true, (209521/500000)⟩, ⟨569, true, (352583/1000000)⟩, ⟨139, true, (415303/1000000)⟩, ⟨359, true, (29669/62500)⟩, ⟨347, false, (80777/200000)⟩, ⟨259, true, (444919/1000000)⟩, ⟨124, true, (12249/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 109, [48, 19, 8, 105, 45], ⟨236, true, (32393/200000)⟩⟩, ⟨.polynomial 6, [108, 105, 107, 15, 79], ⟨358, true, (28959/250000)⟩⟩, ⟨.polynomial 86, [17, 21, 20, 107, 47], ⟨346, true, (201839/1000000)⟩⟩, ⟨.polynomial 111, [95, 50, 92, 49, 18], ⟨45, false, (272239/500000)⟩⟩, ⟨.polynomial 112, [60, 111, 119, 13, 95], ⟨245, true, (222669/1000000)⟩⟩, ⟨.polynomial 11, [54, 6, 21, 101, 78], ⟨59, true, (10749/62500)⟩⟩, ⟨.polynomial 12, [122, 21, 19, 54, 90], ⟨13, true, (266859/1000000)⟩⟩, ⟨.polynomial 87, [0, 104, 20, 27, 85], ⟨17, true, (18853/100000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (18853/100000)⟩, ⟨13, true, (266859/1000000)⟩, ⟨59, true, (10749/62500)⟩, ⟨245, true, (222669/1000000)⟩, ⟨45, false, (272239/500000)⟩, ⟨346, true, (201839/1000000)⟩, ⟨358, true, (28959/250000)⟩, ⟨236, true, (32393/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨17, true, (18853/100000)⟩, ⟨13, true, (266859/1000000)⟩, ⟨59, true, (10749/62500)⟩, ⟨245, true, (222669/1000000)⟩, ⟨45, false, (272239/500000)⟩, ⟨346, true, (201839/1000000)⟩, ⟨358, true, (28959/250000)⟩, ⟨236, true, (32393/200000)⟩, ⟨28, true, (66217/500000)⟩, ⟨569, true, (352583/1000000)⟩, ⟨139, true, (415303/1000000)⟩, ⟨359, true, (29669/62500)⟩, ⟨347, false, (80777/200000)⟩, ⟨259, true, (444919/1000000)⟩, ⟨124, true, (12249/20000)⟩, ⟨235, true, (12663/25000)⟩, ⟨234, true, (451501/1000000)⟩, ⟨78, true, (212597/500000)⟩, ⟨568, false, (391203/1000000)⟩, ⟨135, true, (721199/1000000)⟩, ⟨134, true, (95017/125000)⟩, ⟨58, true, (761433/1000000)⟩, ⟨35, true, (721199/1000000)⟩, ⟨347, true, (31677/125000)⟩, ⟨367, true, (107313/1000000)⟩, ⟨137, true, (37961/100000)⟩, ⟨378, true, (69659/500000)⟩, ⟨468, true, (98403/500000)⟩, ⟨156, false, (596761/1000000)⟩, ⟨467, true, (145973/1000000)⟩, ⟨567, true, (26759/250000)⟩, ⟨56, true, (98073/250000)⟩, ⟨678, true, (147547/1000000)⟩, ⟨67, true, (184647/1000000)⟩, ⟨456, true, (139119/1000000)⟩, ⟨179, true, (126043/1000000)⟩, ⟨78, false, (291941/500000)⟩, ⟨478, true, (49401/250000)⟩, ⟨123, true, (44119/100000)⟩, ⟨15, true, (167689/1000000)⟩, ⟨37, false, (297449/500000)⟩, ⟨25, true, (436003/1000000)⟩, ⟨379, true, (152679/1000000)⟩, ⟨357, true, (188597/1000000)⟩, ⟨247, true, (53769/250000)⟩, ⟨356, true, (182569/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 42, 43, 44, 45, 46, 47, 49, 50, 52, 56, 57, 63, 64, 65, 67, 70, 73, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 13, [38, 66, 14, 25, 49], ⟨127, true, (4876/15625)⟩⟩, ⟨.polynomial 114, [32, 72, 80, 46, 19], ⟨36, true, (6833/50000)⟩⟩, ⟨.polynomial 124, [45, 68, 27, 71, 14], ⟨157, true, (130837/1000000)⟩⟩, ⟨.polynomial 123, [11, 9, 24, 81, 55], ⟨38, true, (4201/40000)⟩⟩, ⟨.polynomial 125, [42, 35, 77, 45, 11, 43, 65], ⟨126, true, (274711/1000000)⟩⟩, ⟨.polynomial 92, [35, 1, 29, 26, 48, 84, 41], ⟨356, true, (189237/1000000)⟩⟩, ⟨.polynomial 22, [79, 50, 30, 20, 31, 83, 64], ⟨167, true, (183381/1000000)⟩⟩, ⟨.polynomial 93, [48, 32, 83, 8, 88, 45, 55], ⟨27, true, (6599/25000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (6599/25000)⟩, ⟨167, true, (183381/1000000)⟩, ⟨356, true, (189237/1000000)⟩, ⟨126, true, (274711/1000000)⟩, ⟨38, true, (4201/40000)⟩, ⟨157, true, (130837/1000000)⟩, ⟨36, true, (6833/50000)⟩, ⟨127, true, (4876/15625)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 27, [39, 18, 17, 9, 10, 81, 56], ⟨69, true, (311473/1000000)⟩⟩, ⟨.polynomial 94, [12, 82, 43, 47, 86, 28, 58], ⟨256, true, (6807/40000)⟩⟩, ⟨.polynomial 95, [13, 35, 79, 48, 86, 30, 58], ⟨247, true, (6997/31250)⟩⟩, ⟨.polynomial 115, [88, 36, 40, 49, 0, 84, 60], ⟨267, true, (17189/125000)⟩⟩, ⟨.polynomial 97, [2, 22, 21, 50, 25, 85, 60], ⟨269, true, (76329/250000)⟩⟩, ⟨.polynomial 28, [44, 39, 92, 56, 34, 37, 53], ⟨568, true, (258707/1000000)⟩⟩, ⟨.polynomial 31, [99, 48, 36, 91, 55, 19, 71], ⟨46, true, (223127/1000000)⟩⟩, ⟨.polynomial 99, [80, 38, 25, 84, 26, 81, 63], ⟨479, true, (60661/500000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (60661/500000)⟩, ⟨46, true, (223127/1000000)⟩, ⟨568, true, (258707/1000000)⟩, ⟨269, true, (76329/250000)⟩, ⟨267, true, (17189/125000)⟩, ⟨247, true, (6997/31250)⟩, ⟨256, true, (6807/40000)⟩, ⟨69, true, (311473/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 126, [36, 46, 82, 10, 41, 50, 44], ⟨347, true, (127163/500000)⟩⟩, ⟨.polynomial 116, [33, 14, 37, 93, 55, 86, 72], ⟨357, true, (194863/1000000)⟩⟩, ⟨.polynomial 100, [103, 4, 33, 97, 59, 89, 79], ⟨268, true, (25491/200000)⟩⟩, ⟨.polynomial 127, [35, 54, 33, 61, 57, 3, 68], ⟨279, true, (5817/25000)⟩⟩, ⟨.polynomial 38, [40, 83, 92, 4, 94, 55, 67], ⟨379, true, (77201/500000)⟩⟩, ⟨.polynomial 41, [13, 102, 97], ⟨25, true, (11249/25000)⟩⟩, ⟨.polynomial 117, [83, 103, 4], ⟨37, false, (73579/125000)⟩⟩, ⟨.polynomial 42, [21, 56, 47], ⟨37, true, (21431/50000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (21431/50000)⟩, ⟨37, false, (73579/125000)⟩, ⟨25, true, (11249/25000)⟩, ⟨379, true, (77201/500000)⟩, ⟨279, true, (5817/25000)⟩, ⟨268, true, (25491/200000)⟩, ⟨357, true, (194863/1000000)⟩, ⟨347, true, (127163/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [106, 24, 90], ⟨14, true, (37453/100000)⟩⟩, ⟨.polynomial 44, [10, 104, 52], ⟨48, true, (512933/1000000)⟩⟩, ⟨.polynomial 118, [85, 105, 12], ⟨56, false, (131197/250000)⟩⟩, ⟨.polynomial 49, [34, 104, 32], ⟨234, true, (114201/250000)⟩⟩, ⟨.polynomial 103, [35, 16, 52], ⟨237, true, (40679/100000)⟩⟩, ⟨.polynomial 119, [18, 28, 95], ⟨124, true, (78621/125000)⟩⟩, ⟨.polynomial 51, [107, 11, 57], ⟨248, true, (417261/1000000)⟩⟩, ⟨.polynomial 55, [19, 12, 63], ⟨278, true, (206257/500000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (206257/500000)⟩, ⟨248, true, (417261/1000000)⟩, ⟨124, true, (78621/125000)⟩, ⟨237, true, (40679/100000)⟩, ⟨234, true, (114201/250000)⟩, ⟨56, false, (131197/250000)⟩, ⟨48, true, (512933/1000000)⟩, ⟨14, true, (37453/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [105, 56, 25], ⟨137, true, (191847/500000)⟩⟩, ⟨.polynomial 60, [99, 62, 26], ⟨146, true, (211177/500000)⟩⟩, ⟨.polynomial 62, [71, 18, 97], ⟨489, true, (205963/500000)⟩⟩, ⟨.polynomial 121, [10, 39], ⟨15, true, (175191/1000000)⟩⟩, ⟨.polynomial 67, [8], ⟨123, true, (114201/250000)⟩⟩, ⟨.polynomial 104, [57], ⟨145, false, (29983/125000)⟩⟩, ⟨.polynomial 68, [57], ⟨345, false, (278801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [101, 115, 120, 31, 13, 8, 107], ⟨478, true, (100561/500000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (100561/500000)⟩, ⟨345, false, (278801/1000000)⟩, ⟨145, false, (29983/125000)⟩, ⟨123, true, (114201/250000)⟩, ⟨15, true, (175191/1000000)⟩, ⟨489, true, (205963/500000)⟩, ⟨146, true, (211177/500000)⟩, ⟨137, true, (191847/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨478, true, (100561/500000)⟩, ⟨345, false, (278801/1000000)⟩, ⟨145, false, (29983/125000)⟩, ⟨123, true, (114201/250000)⟩, ⟨15, true, (175191/1000000)⟩, ⟨489, true, (205963/500000)⟩, ⟨146, true, (211177/500000)⟩, ⟨137, true, (191847/500000)⟩, ⟨278, true, (206257/500000)⟩, ⟨248, true, (417261/1000000)⟩, ⟨124, true, (78621/125000)⟩, ⟨237, true, (40679/100000)⟩, ⟨56, false, (131197/250000)⟩, ⟨14, true, (37453/100000)⟩, ⟨37, true, (21431/50000)⟩, ⟨37, false, (73579/125000)⟩, ⟨25, true, (11249/25000)⟩, ⟨379, true, (77201/500000)⟩, ⟨279, true, (5817/25000)⟩, ⟨268, true, (25491/200000)⟩, ⟨357, true, (194863/1000000)⟩, ⟨347, true, (127163/500000)⟩, ⟨479, true, (60661/500000)⟩, ⟨568, true, (258707/1000000)⟩, ⟨269, true, (76329/250000)⟩, ⟨267, true, (17189/125000)⟩, ⟨247, true, (6997/31250)⟩, ⟨256, true, (6807/40000)⟩, ⟨69, true, (311473/1000000)⟩, ⟨27, true, (6599/25000)⟩, ⟨167, true, (183381/1000000)⟩, ⟨356, true, (189237/1000000)⟩, ⟨126, true, (274711/1000000)⟩, ⟨38, true, (4201/40000)⟩, ⟨157, true, (130837/1000000)⟩, ⟨36, true, (6833/50000)⟩, ⟨127, true, (4876/15625)⟩, ⟨13, true, (266859/1000000)⟩, ⟨346, true, (201839/1000000)⟩, ⟨236, true, (32393/200000)⟩, ⟨569, true, (352583/1000000)⟩, ⟨139, true, (415303/1000000)⟩, ⟨78, true, (212597/500000)⟩, ⟨134, true, (95017/125000)⟩, ⟨58, true, (761433/1000000)⟩, ⟨367, true, (107313/1000000)⟩, ⟨378, true, (69659/500000)⟩, ⟨567, true, (26759/250000)⟩, ⟨56, true, (98073/250000)⟩, ⟨67, true, (184647/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 47, 49, 50, 57, 60, 61, 64, 66, 70, 71, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 31, 48, 35, 84, 41, 69], ⟨169, true, (59313/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 21, 86, 15, 34, 64], ⟨78, false, (36093/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 22, 87, 16, 86, 43, 71], ⟨179, true, (127197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [67, 77, 31, 38, 45, 49, 70], ⟨678, true, (147927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [16, 51, 53, 89, 48, 27], ⟨578, true, (50287/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [3, 1, 88, 54, 92, 78, 77], ⟨456, true, (28129/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 44, 87, 45, 35, 20, 92], ⟨67, true, (7703/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [67, 81, 31, 46, 16, 85, 12], ⟨468, true, (12603/62500)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (12603/62500)⟩, ⟨67, true, (7703/40000)⟩, ⟨456, true, (28129/200000)⟩, ⟨578, true, (50287/250000)⟩, ⟨678, true, (147927/1000000)⟩, ⟨179, true, (127197/1000000)⟩, ⟨78, false, (36093/62500)⟩, ⟨169, true, (59313/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [68, 82, 32, 47, 16, 54, 75], ⟨678, true, (151243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 79, 45, 35, 12, 62], ⟨137, false, (255561/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 2, 29, 91, 26, 97, 54], ⟨56, true, (199607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [69, 3, 30, 92, 91, 84, 6], ⟨567, true, (108239/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [69, 46, 48, 92, 93, 6, 18], ⟨467, true, (148747/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 81, 32, 45, 31, 10, 80], ⟨679, true, (114137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [67, 20, 91, 52, 15, 16], ⟨456, false, (240253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [68, 85, 22, 36, 52, 28], ⟨17, true, (192269/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (192269/1000000)⟩, ⟨456, false, (240253/1000000)⟩, ⟨679, true, (114137/1000000)⟩, ⟨467, true, (148747/1000000)⟩, ⟨567, true, (108239/1000000)⟩, ⟨56, true, (199607/500000)⟩, ⟨137, false, (255561/500000)⟩, ⟨678, true, (151243/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [69, 86, 23, 37, 19, 26], ⟨127, true, (64761/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [70, 87, 24, 38, 70], ⟨147, false, (9539/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [70, 52, 25, 38, 70], ⟨157, false, (148969/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 49, 64, 96, 22, 30], ⟨236, true, (6797/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 50, 65, 97, 63, 41], ⟨346, true, (20587/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 51, 66, 98, 74, 3], ⟨146, false, (28819/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 52, 67, 99, 74, 3], ⟨156, false, (367/625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [1, 53, 10, 93, 101, 99, 98], ⟨378, true, (141001/1000000)⟩⟩]
def state64 : List Endpoint := [⟨378, true, (141001/1000000)⟩, ⟨156, false, (367/625)⟩, ⟨146, false, (28819/50000)⟩, ⟨346, true, (20587/100000)⟩, ⟨236, true, (6797/40000)⟩, ⟨157, false, (148969/500000)⟩, ⟨147, false, (9539/40000)⟩, ⟨127, true, (64761/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨378, true, (141001/1000000)⟩, ⟨156, false, (367/625)⟩, ⟨146, false, (28819/50000)⟩, ⟨346, true, (20587/100000)⟩, ⟨236, true, (6797/40000)⟩, ⟨127, true, (64761/200000)⟩, ⟨17, true, (192269/1000000)⟩, ⟨456, false, (240253/1000000)⟩, ⟨679, true, (114137/1000000)⟩, ⟨467, true, (148747/1000000)⟩, ⟨567, true, (108239/1000000)⟩, ⟨56, true, (199607/500000)⟩, ⟨137, false, (255561/500000)⟩, ⟨678, true, (151243/1000000)⟩, ⟨468, true, (12603/62500)⟩, ⟨67, true, (7703/40000)⟩, ⟨456, true, (28129/200000)⟩, ⟨179, true, (127197/1000000)⟩, ⟨78, false, (36093/62500)⟩, ⟨169, true, (59313/250000)⟩, ⟨478, true, (100561/500000)⟩, ⟨123, true, (114201/250000)⟩, ⟨15, true, (175191/1000000)⟩, ⟨56, false, (131197/250000)⟩, ⟨37, false, (73579/125000)⟩, ⟨25, true, (11249/25000)⟩, ⟨379, true, (77201/500000)⟩, ⟨279, true, (5817/25000)⟩, ⟨357, true, (194863/1000000)⟩, ⟨479, true, (60661/500000)⟩, ⟨267, true, (17189/125000)⟩, ⟨247, true, (6997/31250)⟩, ⟨256, true, (6807/40000)⟩, ⟨167, true, (183381/1000000)⟩, ⟨356, true, (189237/1000000)⟩, ⟨38, true, (4201/40000)⟩, ⟨157, true, (130837/1000000)⟩, ⟨36, true, (6833/50000)⟩, ⟨569, true, (352583/1000000)⟩, ⟨139, true, (415303/1000000)⟩, ⟨134, true, (95017/125000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 36, 39, 40, 41, 42, 44, 46, 49, 50, 51, 54, 55, 57, 58, 59, 64, 65, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 33, 9, 60, 61, 59, 38], ⟨579, true, (33721/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [42, 58, 30, 21, 41, 67, 40], ⟨137, true, (95969/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 59, 31, 22, 5, 67, 66], ⟨367, true, (3383/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 36, 13, 39, 72, 43, 6], ⟨347, true, (32401/125000)⟩⟩, ⟨.polynomial 70, [14, 17], ⟨58, true, (191583/250000)⟩⟩, ⟨.polynomial 71, [2, 14], ⟨134, true, (763853/1000000)⟩⟩, ⟨.polynomial 72, [3, 16], ⟨135, true, (144669/200000)⟩⟩, ⟨.polynomial 128, [44, 18, 41], ⟨35, true, (725111/1000000)⟩⟩]
def state65 : List Endpoint := [⟨35, true, (725111/1000000)⟩, ⟨135, true, (144669/200000)⟩, ⟨134, true, (763853/1000000)⟩, ⟨58, true, (191583/250000)⟩, ⟨347, true, (32401/125000)⟩, ⟨367, true, (3383/31250)⟩, ⟨137, true, (95969/250000)⟩, ⟨579, true, (33721/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [84, 14, 68], ⟨14, true, (378269/1000000)⟩⟩, ⟨.polynomial 105, [63, 20, 82], ⟨568, false, (384281/1000000)⟩⟩, ⟨.polynomial 107, [14, 81, 13], ⟨234, true, (93759/200000)⟩⟩, ⟨.polynomial 76, [15, 43, 45], ⟨235, true, (529337/1000000)⟩⟩, ⟨.polynomial 108, [16, 42, 9], ⟨237, true, (415693/1000000)⟩⟩, ⟨.polynomial 122, [44, 18, 73], ⟨124, true, (640709/1000000)⟩⟩, ⟨.polynomial 79, [84, 41, 13], ⟨259, true, (115141/250000)⟩⟩, ⟨.polynomial 1, [59, 13, 75], ⟨347, false, (399619/1000000)⟩⟩]
def state66 : List Endpoint := [⟨347, false, (399619/1000000)⟩, ⟨259, true, (115141/250000)⟩, ⟨124, true, (640709/1000000)⟩, ⟨237, true, (415693/1000000)⟩, ⟨235, true, (529337/1000000)⟩, ⟨234, true, (93759/200000)⟩, ⟨568, false, (384281/1000000)⟩, ⟨14, true, (378269/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [44, 42, 15], ⟨359, true, (484149/1000000)⟩⟩, ⟨.polynomial 129, [84, 14, 50], ⟨137, true, (384637/1000000)⟩⟩, ⟨.polynomial 81, [85, 82, 37], ⟨139, true, (105813/250000)⟩⟩, ⟨.polynomial 84, [29, 18, 27], ⟨569, true, (17863/50000)⟩⟩, ⟨.polynomial 2, [99, 15, 45, 55, 75], ⟨28, true, (135227/1000000)⟩⟩, ⟨.polynomial 109, [42, 18, 8, 88, 33], ⟨236, true, (172387/1000000)⟩⟩, ⟨.polynomial 6, [91, 88, 90, 15, 66], ⟨358, true, (116063/1000000)⟩⟩, ⟨.polynomial 86, [17, 20, 19, 90, 35], ⟨346, true, (52237/250000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (52237/250000)⟩, ⟨358, true, (116063/1000000)⟩, ⟨236, true, (172387/1000000)⟩, ⟨28, true, (135227/1000000)⟩, ⟨569, true, (17863/50000)⟩, ⟨139, true, (105813/250000)⟩, ⟨137, true, (384637/1000000)⟩, ⟨359, true, (484149/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 112, [49, 93, 101, 12, 79], ⟨245, true, (115949/500000)⟩⟩, ⟨.polynomial 12, [103, 19, 16, 46, 75], ⟨13, true, (278191/1000000)⟩⟩, ⟨.polynomial 87, [0, 86, 17, 8, 70], ⟨17, true, (39103/200000)⟩⟩, ⟨.polynomial 114, [38, 92, 100, 61, 17], ⟨36, true, (142411/1000000)⟩⟩, ⟨.polynomial 124, [56, 88, 10, 91, 12], ⟨157, true, (67431/500000)⟩⟩, ⟨.polynomial 123, [8, 6, 24, 101, 76], ⟨38, true, (26503/250000)⟩⟩, ⟨.polynomial 125, [51, 41, 97, 55, 8, 52, 85], ⟨126, true, (145129/500000)⟩⟩, ⟨.polynomial 92, [41, 1, 28, 26, 59, 104, 49], ⟨356, true, (194907/1000000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (194907/1000000)⟩, ⟨126, true, (145129/500000)⟩, ⟨38, true, (26503/250000)⟩, ⟨157, true, (67431/500000)⟩, ⟨36, true, (142411/1000000)⟩, ⟨17, true, (39103/200000)⟩, ⟨13, true, (278191/1000000)⟩, ⟨245, true, (115949/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 22, [99, 63, 29, 18, 14, 103, 85], ⟨167, true, (190843/1000000)⟩⟩, ⟨.polynomial 93, [58, 15, 103, 7, 108, 54, 76], ⟨27, true, (68861/250000)⟩⟩, ⟨.polynomial 94, [9, 101, 50, 55, 105, 27, 78], ⟨256, true, (34931/200000)⟩⟩, ⟨.polynomial 95, [10, 17, 98, 56, 105, 29, 78], ⟨247, true, (115641/500000)⟩⟩, ⟨.polynomial 96, [1, 18, 46, 57, 106, 103, 79], ⟨267, true, (142923/1000000)⟩⟩, ⟨.polynomial 97, [2, 18, 17, 58, 22, 104, 80], ⟨269, true, (319401/1000000)⟩⟩, ⟨.polynomial 28, [49, 38, 111, 66, 33, 35, 62], ⟨568, true, (267351/1000000)⟩⟩, ⟨.polynomial 31, [118, 55, 31, 110, 64, 15, 91], ⟨46, true, (231787/1000000)⟩⟩]
def state69 : List Endpoint := [⟨46, true, (231787/1000000)⟩, ⟨568, true, (267351/1000000)⟩, ⟨269, true, (319401/1000000)⟩, ⟨267, true, (142923/1000000)⟩, ⟨247, true, (115641/500000)⟩, ⟨256, true, (34931/200000)⟩, ⟨27, true, (68861/250000)⟩, ⟨167, true, (190843/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨46, true, (231787/1000000)⟩, ⟨568, true, (267351/1000000)⟩, ⟨269, true, (319401/1000000)⟩, ⟨267, true, (142923/1000000)⟩, ⟨247, true, (115641/500000)⟩, ⟨256, true, (34931/200000)⟩, ⟨27, true, (68861/250000)⟩, ⟨167, true, (190843/1000000)⟩, ⟨356, true, (194907/1000000)⟩, ⟨126, true, (145129/500000)⟩, ⟨38, true, (26503/250000)⟩, ⟨157, true, (67431/500000)⟩, ⟨36, true, (142411/1000000)⟩, ⟨17, true, (39103/200000)⟩, ⟨13, true, (278191/1000000)⟩, ⟨346, true, (52237/250000)⟩, ⟨236, true, (172387/1000000)⟩, ⟨569, true, (17863/50000)⟩, ⟨139, true, (105813/250000)⟩, ⟨137, true, (384637/1000000)⟩, ⟨359, true, (484149/1000000)⟩, ⟨124, true, (640709/1000000)⟩, ⟨237, true, (415693/1000000)⟩, ⟨235, true, (529337/1000000)⟩, ⟨234, true, (93759/200000)⟩, ⟨134, true, (763853/1000000)⟩, ⟨58, true, (191583/250000)⟩, ⟨347, true, (32401/125000)⟩, ⟨367, true, (3383/31250)⟩, ⟨378, true, (141001/1000000)⟩, ⟨156, false, (367/625)⟩, ⟨456, false, (240253/1000000)⟩, ⟨467, true, (148747/1000000)⟩, ⟨567, true, (108239/1000000)⟩, ⟨56, true, (199607/500000)⟩, ⟨678, true, (151243/1000000)⟩, ⟨468, true, (12603/62500)⟩, ⟨67, true, (7703/40000)⟩, ⟨456, true, (28129/200000)⟩, ⟨179, true, (127197/1000000)⟩, ⟨478, true, (100561/500000)⟩, ⟨123, true, (114201/250000)⟩, ⟨56, false, (131197/250000)⟩, ⟨37, false, (73579/125000)⟩, ⟨25, true, (11249/25000)⟩, ⟨379, true, (77201/500000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 26, 27, 28, 29, 34, 35, 36, 37, 40, 41, 47, 49, 50, 51, 53, 54, 55, 56, 57, 60, 61, 63, 64, 65, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 99, [64, 27, 18, 68, 20, 65, 48], ⟨479, true, (61891/500000)⟩⟩, ⟨.polynomial 126, [26, 34, 66, 9, 20, 39, 31], ⟨347, true, (131899/500000)⟩⟩, ⟨.polynomial 116, [26, 13, 27, 77, 43, 70, 57], ⟨357, true, (12603/62500)⟩⟩, ⟨.polynomial 130, [87, 14, 26, 16, 47, 22, 63], ⟨127, true, (82461/250000)⟩⟩, ⟨.polynomial 131, [88, 39, 26, 82, 10, 74, 47], ⟨268, true, (13309/100000)⟩⟩, ⟨.polynomial 127, [29, 44, 26, 50, 46, 4, 54], ⟨279, true, (245409/1000000)⟩⟩, ⟨.polynomial 38, [31, 68, 77, 5, 79, 45, 53], ⟨379, true, (31183/200000)⟩⟩, ⟨.polynomial 132, [51, 67, 30], ⟨23, true, (51401/500000)⟩⟩]
def state70 : List Endpoint := [⟨23, true, (51401/500000)⟩, ⟨379, true, (31183/200000)⟩, ⟨279, true, (245409/1000000)⟩, ⟨268, true, (13309/100000)⟩, ⟨127, true, (82461/250000)⟩, ⟨357, true, (12603/62500)⟩, ⟨347, true, (131899/500000)⟩, ⟨479, true, (61891/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 41, [14, 88, 83], ⟨25, true, (115361/250000)⟩⟩, ⟨.polynomial 117, [69, 89, 6], ⟨37, false, (581847/1000000)⟩⟩, ⟨.polynomial 42, [22, 47, 38], ⟨37, true, (221621/500000)⟩⟩, ⟨.polynomial 133, [11, 53, 42], ⟨45, false, (266627/500000)⟩⟩, ⟨.polynomial 43, [93, 25, 77], ⟨14, true, (76303/200000)⟩⟩, ⟨.polynomial 44, [13, 91, 49], ⟨48, true, (105287/200000)⟩⟩, ⟨.polynomial 118, [73, 92, 15], ⟨56, false, (32259/62500)⟩⟩, ⟨.polynomial 49, [31, 91, 30], ⟨234, true, (94867/200000)⟩⟩]
def state71 : List Endpoint := [⟨234, true, (94867/200000)⟩, ⟨56, false, (32259/62500)⟩, ⟨48, true, (105287/200000)⟩, ⟨14, true, (76303/200000)⟩, ⟨45, false, (266627/500000)⟩, ⟨37, true, (221621/500000)⟩, ⟨37, false, (581847/1000000)⟩, ⟨25, true, (115361/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 103, [32, 19, 44], ⟨237, true, (211783/500000)⟩⟩, ⟨.polynomial 119, [21, 13, 82], ⟨124, true, (327063/500000)⟩⟩, ⟨.polynomial 51, [94, 13, 54], ⟨248, true, (213869/500000)⟩⟩, ⟨.polynomial 53, [24, 14, 20], ⟨258, true, (71887/125000)⟩⟩, ⟨.polynomial 55, [23, 15, 55], ⟨278, true, (53407/125000)⟩⟩, ⟨.polynomial 58, [93, 49, 28], ⟨137, true, (392099/1000000)⟩⟩, ⟨.polynomial 60, [87, 54, 29], ⟨146, true, (43259/100000)⟩⟩, ⟨.polynomial 62, [63, 22, 85], ⟨489, true, (26119/62500)⟩⟩]
def state72 : List Endpoint := [⟨489, true, (26119/62500)⟩, ⟨146, true, (43259/100000)⟩, ⟨137, true, (392099/1000000)⟩, ⟨278, true, (53407/125000)⟩, ⟨258, true, (71887/125000)⟩, ⟨248, true, (213869/500000)⟩, ⟨124, true, (327063/500000)⟩, ⟨237, true, (211783/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 121, [11, 12], ⟨15, true, (45661/250000)⟩⟩, ⟨.polynomial 67, [9], ⟨123, true, (94867/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 101, 106, 32, 12, 7, 93], ⟨478, true, (40921/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 35, 61, 39, 106, 45, 91], ⟨169, true, (121709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [88, 25, 108, 17, 38, 87], ⟨78, false, (285299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 26, 109, 18, 108, 47, 93], ⟨179, true, (128041/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [15, 63, 67, 110, 56, 31], ⟨578, true, (208877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [2, 66, 109, 68, 113, 99, 98], ⟨456, true, (142301/1000000)⟩⟩]
def state73 : List Endpoint := [⟨456, true, (142301/1000000)⟩, ⟨578, true, (208877/1000000)⟩, ⟨179, true, (128041/1000000)⟩, ⟨78, false, (285299/500000)⟩, ⟨169, true, (121709/500000)⟩, ⟨478, true, (40921/200000)⟩, ⟨123, true, (94867/200000)⟩, ⟨15, true, (45661/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨456, true, (142301/1000000)⟩, ⟨578, true, (208877/1000000)⟩, ⟨179, true, (128041/1000000)⟩, ⟨169, true, (121709/500000)⟩, ⟨478, true, (40921/200000)⟩, ⟨123, true, (94867/200000)⟩, ⟨15, true, (45661/250000)⟩, ⟨489, true, (26119/62500)⟩, ⟨146, true, (43259/100000)⟩, ⟨137, true, (392099/1000000)⟩, ⟨278, true, (53407/125000)⟩, ⟨258, true, (71887/125000)⟩, ⟨248, true, (213869/500000)⟩, ⟨124, true, (327063/500000)⟩, ⟨237, true, (211783/500000)⟩, ⟨14, true, (76303/200000)⟩, ⟨37, true, (221621/500000)⟩, ⟨37, false, (581847/1000000)⟩, ⟨25, true, (115361/250000)⟩, ⟨23, true, (51401/500000)⟩, ⟨379, true, (31183/200000)⟩, ⟨279, true, (245409/1000000)⟩, ⟨268, true, (13309/100000)⟩, ⟨127, true, (82461/250000)⟩, ⟨357, true, (12603/62500)⟩, ⟨347, true, (131899/500000)⟩, ⟨479, true, (61891/500000)⟩, ⟨269, true, (319401/1000000)⟩, ⟨267, true, (142923/1000000)⟩, ⟨247, true, (115641/500000)⟩, ⟨256, true, (34931/200000)⟩, ⟨27, true, (68861/250000)⟩, ⟨167, true, (190843/1000000)⟩, ⟨356, true, (194907/1000000)⟩, ⟨126, true, (145129/500000)⟩, ⟨38, true, (26503/250000)⟩, ⟨157, true, (67431/500000)⟩, ⟨36, true, (142411/1000000)⟩, ⟨13, true, (278191/1000000)⟩, ⟨346, true, (52237/250000)⟩, ⟨236, true, (172387/1000000)⟩, ⟨569, true, (17863/50000)⟩, ⟨134, true, (763853/1000000)⟩, ⟨58, true, (191583/250000)⟩, ⟨367, true, (3383/31250)⟩, ⟨378, true, (141001/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 57, 58, 60, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 39, 76, 40, 31, 16, 81], ⟨67, true, (200113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [57, 70, 28, 41, 13, 74, 8], ⟨468, true, (8349/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [58, 71, 29, 42, 12, 47, 64], ⟨678, true, (38661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 68, 26, 32, 8, 52], ⟨137, false, (501883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 2, 26, 80, 22, 86, 47], ⟨56, true, (405369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 3, 27, 81, 80, 73, 6], ⟨567, true, (6833/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 42, 29, 81, 82, 6, 14], ⟨467, true, (151621/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [58, 70, 29, 41, 28, 9, 69], ⟨679, true, (115951/1000000)⟩⟩]
def state74 : List Endpoint := [⟨679, true, (115951/1000000)⟩, ⟨467, true, (151621/1000000)⟩, ⟨567, true, (6833/62500)⟩, ⟨56, true, (405369/1000000)⟩, ⟨137, false, (501883/1000000)⟩, ⟨678, true, (38661/250000)⟩, ⟨468, true, (8349/40000)⟩, ⟨67, true, (200113/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 73, 17, 33, 46, 23], ⟨17, true, (200187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 74, 18, 34, 14, 22], ⟨127, true, (342951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [59, 75, 19, 35, 59], ⟨347, false, (97849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [60, 76, 20, 36, 60], ⟨147, false, (110299/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [60, 48, 21, 36, 60], ⟨157, false, (70687/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,7, false⟩, [9, 45, 57, 85, 30, 4], ⟨67, false, (152673/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [10, 46, 58, 86, 19, 28], ⟨236, true, (180801/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 47, 59, 87, 57, 40], ⟨346, true, (42729/200000)⟩⟩]
def state75 : List Endpoint := [⟨346, true, (42729/200000)⟩, ⟨236, true, (180801/1000000)⟩, ⟨67, false, (152673/500000)⟩, ⟨157, false, (70687/250000)⟩, ⟨147, false, (110299/500000)⟩, ⟨347, false, (97849/250000)⟩, ⟨127, true, (342951/1000000)⟩, ⟨17, true, (200187/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 48, 60, 88, 65, 4], ⟨146, false, (70737/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 49, 61, 89, 65, 4], ⟨156, false, (577413/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [1, 50, 11, 83, 91, 89, 88], ⟨378, true, (28567/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 51, 12, 84, 85, 83, 60], ⟨579, true, (34107/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [66, 82, 46, 24, 4, 90, 89], ⟨367, true, (109307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 53, 15, 57, 95, 63, 5], ⟨347, true, (265803/1000000)⟩⟩, ⟨.polynomial 70, [16, 19], ⟨58, true, (385411/500000)⟩⟩, ⟨.polynomial 71, [2, 16], ⟨134, true, (383889/500000)⟩⟩]
def state76 : List Endpoint := [⟨134, true, (383889/500000)⟩, ⟨58, true, (385411/500000)⟩, ⟨347, true, (265803/1000000)⟩, ⟨367, true, (109307/1000000)⟩, ⟨579, true, (34107/250000)⟩, ⟨378, true, (28567/200000)⟩, ⟨156, false, (577413/1000000)⟩, ⟨146, false, (70737/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 128, [61, 19, 57], ⟨35, true, (742687/1000000)⟩⟩, ⟨.polynomial 134, [62, 24, 4], ⟨37, true, (451831/1000000)⟩⟩, ⟨.polynomial 74, [107, 17, 91], ⟨14, true, (386187/1000000)⟩⟩, ⟨.polynomial 105, [86, 22, 105], ⟨568, false, (189063/500000)⟩⟩, ⟨.polynomial 107, [13, 104, 12], ⟨234, true, (243723/500000)⟩⟩, ⟨.polynomial 76, [14, 59, 62], ⟨235, true, (550363/1000000)⟩⟩, ⟨.polynomial 108, [15, 58, 9], ⟨237, true, (433031/1000000)⟩⟩, ⟨.polynomial 122, [60, 21, 96], ⟨124, true, (667233/1000000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (667233/1000000)⟩, ⟨237, true, (433031/1000000)⟩, ⟨235, true, (550363/1000000)⟩, ⟨234, true, (243723/500000)⟩, ⟨568, false, (189063/500000)⟩, ⟨14, true, (386187/1000000)⟩, ⟨37, true, (451831/1000000)⟩, ⟨35, true, (742687/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨124, true, (667233/1000000)⟩, ⟨237, true, (433031/1000000)⟩, ⟨235, true, (550363/1000000)⟩, ⟨234, true, (243723/500000)⟩, ⟨568, false, (189063/500000)⟩, ⟨14, true, (386187/1000000)⟩, ⟨37, true, (451831/1000000)⟩, ⟨35, true, (742687/1000000)⟩, ⟨134, true, (383889/500000)⟩, ⟨58, true, (385411/500000)⟩, ⟨347, true, (265803/1000000)⟩, ⟨367, true, (109307/1000000)⟩, ⟨579, true, (34107/250000)⟩, ⟨378, true, (28567/200000)⟩, ⟨156, false, (577413/1000000)⟩, ⟨67, false, (152673/500000)⟩, ⟨347, false, (97849/250000)⟩, ⟨679, true, (115951/1000000)⟩, ⟨467, true, (151621/1000000)⟩, ⟨567, true, (6833/62500)⟩, ⟨56, true, (405369/1000000)⟩, ⟨137, false, (501883/1000000)⟩, ⟨678, true, (38661/250000)⟩, ⟨468, true, (8349/40000)⟩, ⟨67, true, (200113/1000000)⟩, ⟨456, true, (142301/1000000)⟩, ⟨578, true, (208877/1000000)⟩, ⟨179, true, (128041/1000000)⟩, ⟨169, true, (121709/500000)⟩, ⟨478, true, (40921/200000)⟩, ⟨123, true, (94867/200000)⟩, ⟨15, true, (45661/250000)⟩, ⟨137, true, (392099/1000000)⟩, ⟨258, true, (71887/125000)⟩, ⟨37, false, (581847/1000000)⟩, ⟨25, true, (115361/250000)⟩, ⟨23, true, (51401/500000)⟩, ⟨379, true, (31183/200000)⟩, ⟨279, true, (245409/1000000)⟩, ⟨357, true, (12603/62500)⟩, ⟨247, true, (115641/500000)⟩, ⟨167, true, (190843/1000000)⟩, ⟨38, true, (26503/250000)⟩, ⟨157, true, (67431/500000)⟩, ⟨13, true, (278191/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 43, 49, 50, 51, 52, 53, 56, 61, 64, 67, 68, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 79, [74, 38, 12], ⟨259, true, (474837/1000000)⟩⟩, ⟨.polynomial 135, [40, 33, 44], ⟨135, true, (728609/1000000)⟩⟩, ⟨.polynomial 80, [41, 39, 14], ⟨359, true, (493991/1000000)⟩⟩, ⟨.polynomial 129, [74, 14, 44], ⟨137, true, (7863/20000)⟩⟩, ⟨.polynomial 81, [75, 72, 32], ⟨139, true, (214709/500000)⟩⟩, ⟨.polynomial 84, [24, 17, 22], ⟨569, true, (361707/1000000)⟩⟩, ⟨.polynomial 85, [32, 18, 67], ⟨589, true, (87661/200000)⟩⟩, ⟨.polynomial 2, [43, 16, 42, 49, 66], ⟨28, true, (146219/1000000)⟩⟩]
def state78 : List Endpoint := [⟨28, true, (146219/1000000)⟩, ⟨589, true, (87661/200000)⟩, ⟨569, true, (361707/1000000)⟩, ⟨139, true, (214709/500000)⟩, ⟨137, true, (7863/20000)⟩, ⟨359, true, (493991/1000000)⟩, ⟨135, true, (728609/1000000)⟩, ⟨259, true, (474837/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 136, [52, 19, 14, 79, 29], ⟨36, true, (144313/1000000)⟩⟩, ⟨.polynomial 109, [39, 20, 10, 80, 30], ⟨236, true, (45887/250000)⟩⟩, ⟨.polynomial 6, [83, 80, 82, 8, 58], ⟨358, true, (58311/500000)⟩⟩, ⟨.polynomial 86, [19, 22, 21, 82, 32], ⟨346, true, (216471/1000000)⟩⟩, ⟨.polynomial 112, [47, 85, 93, 14, 71], ⟨245, true, (240209/1000000)⟩⟩, ⟨.polynomial 12, [95, 21, 18, 43, 67], ⟨13, true, (145229/500000)⟩⟩, ⟨.polynomial 87, [0, 78, 19, 10, 62], ⟨17, true, (102021/500000)⟩⟩, ⟨.polynomial 137, [6, 34, 35, 26, 30], ⟨356, true, (196783/1000000)⟩⟩]
def state79 : List Endpoint := [⟨356, true, (196783/1000000)⟩, ⟨17, true, (102021/500000)⟩, ⟨13, true, (145229/500000)⟩, ⟨245, true, (240209/1000000)⟩, ⟨346, true, (216471/1000000)⟩, ⟨358, true, (58311/500000)⟩, ⟨236, true, (45887/250000)⟩, ⟨36, true, (144313/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 114, [36, 85, 93, 0, 20], ⟨36, true, (148099/1000000)⟩⟩, ⟨.polynomial 124, [56, 81, 13, 84, 33], ⟨157, true, (14133/100000)⟩⟩, ⟨.polynomial 123, [10, 7, 27, 94, 69], ⟨38, true, (6761/62500)⟩⟩, ⟨.polynomial 125, [49, 39, 90, 54, 9, 50, 78], ⟨126, true, (306583/1000000)⟩⟩, ⟨.polynomial 22, [91, 60, 31, 20, 16, 95, 77], ⟨167, true, (6203/31250)⟩⟩, ⟨.polynomial 24, [29, 95, 85, 23, 17, 8, 73], ⟨347, true, (132957/500000)⟩⟩, ⟨.polynomial 93, [57, 18, 96, 8, 101, 52, 69], ⟨27, true, (288127/1000000)⟩⟩, ⟨.polynomial 94, [10, 94, 48, 53, 98, 21, 71], ⟨256, true, (35961/200000)⟩⟩]
def state80 : List Endpoint := [⟨256, true, (35961/200000)⟩, ⟨27, true, (288127/1000000)⟩, ⟨347, true, (132957/500000)⟩, ⟨167, true, (6203/31250)⟩, ⟨126, true, (306583/1000000)⟩, ⟨38, true, (6761/62500)⟩, ⟨157, true, (14133/100000)⟩, ⟨36, true, (148099/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 95, [11, 20, 91, 54, 98, 32, 71], ⟨247, true, (239539/1000000)⟩⟩, ⟨.polynomial 96, [1, 21, 44, 55, 99, 96, 72], ⟨267, true, (37421/250000)⟩⟩, ⟨.polynomial 97, [2, 21, 20, 56, 25, 97, 73], ⟨269, true, (334219/1000000)⟩⟩, ⟨.polynomial 138, [60, 95, 20, 17, 26, 96, 76], ⟨356, true, (50797/250000)⟩⟩, ⟨.polynomial 28, [48, 41, 105, 67, 37, 39, 62], ⟨568, true, (276551/1000000)⟩⟩, ⟨.polynomial 31, [65, 54, 36, 104, 64, 17, 85], ⟨46, true, (60953/250000)⟩⟩, ⟨.polynomial 99, [93, 8, 25, 97, 27, 94, 77], ⟨479, true, (7887/62500)⟩⟩, ⟨.polynomial 126, [39, 50, 95, 3, 27, 56, 45], ⟨347, true, (68747/250000)⟩⟩]
def state81 : List Endpoint := [⟨347, true, (68747/250000)⟩, ⟨479, true, (7887/62500)⟩, ⟨46, true, (60953/250000)⟩, ⟨568, true, (276551/1000000)⟩, ⟨356, true, (50797/250000)⟩, ⟨269, true, (334219/1000000)⟩, ⟨267, true, (37421/250000)⟩, ⟨247, true, (239539/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨347, true, (68747/250000)⟩, ⟨479, true, (7887/62500)⟩, ⟨46, true, (60953/250000)⟩, ⟨568, true, (276551/1000000)⟩, ⟨356, true, (50797/250000)⟩, ⟨269, true, (334219/1000000)⟩, ⟨267, true, (37421/250000)⟩, ⟨247, true, (239539/1000000)⟩, ⟨256, true, (35961/200000)⟩, ⟨27, true, (288127/1000000)⟩, ⟨167, true, (6203/31250)⟩, ⟨126, true, (306583/1000000)⟩, ⟨38, true, (6761/62500)⟩, ⟨157, true, (14133/100000)⟩, ⟨36, true, (148099/1000000)⟩, ⟨17, true, (102021/500000)⟩, ⟨13, true, (145229/500000)⟩, ⟨346, true, (216471/1000000)⟩, ⟨236, true, (45887/250000)⟩, ⟨569, true, (361707/1000000)⟩, ⟨139, true, (214709/500000)⟩, ⟨137, true, (7863/20000)⟩, ⟨124, true, (667233/1000000)⟩, ⟨237, true, (433031/1000000)⟩, ⟨235, true, (550363/1000000)⟩, ⟨234, true, (243723/500000)⟩, ⟨134, true, (383889/500000)⟩, ⟨367, true, (109307/1000000)⟩, ⟨378, true, (28567/200000)⟩, ⟨467, true, (151621/1000000)⟩, ⟨567, true, (6833/62500)⟩, ⟨56, true, (405369/1000000)⟩, ⟨678, true, (38661/250000)⟩, ⟨468, true, (8349/40000)⟩, ⟨67, true, (200113/1000000)⟩, ⟨179, true, (128041/1000000)⟩, ⟨478, true, (40921/200000)⟩, ⟨123, true, (94867/200000)⟩, ⟨37, false, (581847/1000000)⟩, ⟨25, true, (115361/250000)⟩, ⟨23, true, (51401/500000)⟩, ⟨379, true, (31183/200000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12927252577/15750250000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 22, 26, 27, 28, 32, 33, 34, 35, 40, 43, 45, 50, 51, 52, 54, 55, 56, 59, 61, 62, 66, 67, 68, 69, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 116, [25, 13, 26, 70, 37, 63, 50], ⟨357, true, (210391/1000000)⟩⟩, ⟨.polynomial 130, [41, 14, 25, 16, 40, 22, 56], ⟨127, true, (351677/1000000)⟩⟩, ⟨.polynomial 131, [42, 34, 25, 75, 11, 67, 40], ⟨268, true, (142589/1000000)⟩⟩, ⟨.polynomial 127, [28, 38, 25, 44, 40, 4, 48], ⟨279, true, (258189/1000000)⟩⟩, ⟨.polynomial 38, [30, 61, 70, 5, 72, 39, 47], ⟨379, true, (157397/1000000)⟩⟩, ⟨.polynomial 139, [14, 43, 28], ⟨23, true, (139311/1000000)⟩⟩, ⟨.polynomial 41, [15, 81, 76], ⟨25, true, (474127/1000000)⟩⟩, ⟨.polynomial 117, [62, 82, 6], ⟨37, false, (35819/62500)⟩⟩]
def state82 : List Endpoint := [⟨37, false, (35819/62500)⟩, ⟨25, true, (474127/1000000)⟩, ⟨23, true, (139311/1000000)⟩, ⟨379, true, (157397/1000000)⟩, ⟨279, true, (258189/1000000)⟩, ⟨268, true, (142589/1000000)⟩, ⟨127, true, (351677/1000000)⟩, ⟨357, true, (210391/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 42, [22, 42, 35], ⟨37, true, (457519/1000000)⟩⟩, ⟨.polynomial 43, [85, 24, 69], ⟨14, true, (195021/500000)⟩⟩, ⟨.polynomial 44, [12, 83, 43], ⟨48, true, (545537/1000000)⟩⟩, ⟨.polynomial 118, [65, 84, 14], ⟨56, false, (7921/15625)⟩⟩, ⟨.polynomial 118, [43, 85, 15], ⟨58, true, (19373/25000)⟩⟩, ⟨.polynomial 49, [31, 84, 30], ⟨234, true, (493019/1000000)⟩⟩, ⟨.polynomial 103, [32, 20, 41], ⟨237, true, (442539/1000000)⟩⟩, ⟨.polynomial 119, [22, 13, 75], ⟨124, true, (85527/125000)⟩⟩]
def state83 : List Endpoint := [⟨124, true, (85527/125000)⟩, ⟨237, true, (442539/1000000)⟩, ⟨234, true, (493019/1000000)⟩, ⟨58, true, (19373/25000)⟩, ⟨56, false, (7921/15625)⟩, ⟨48, true, (545537/1000000)⟩, ⟨14, true, (195021/500000)⟩, ⟨37, true, (457519/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 51, [87, 13, 49], ⟨248, true, (222157/500000)⟩⟩, ⟨.polynomial 53, [25, 14, 20], ⟨258, true, (119789/200000)⟩⟩, ⟨.polynomial 55, [24, 15, 50], ⟨278, true, (446917/1000000)⟩⟩, ⟨.polynomial 140, [18, 40, 32], ⟨135, true, (744871/1000000)⟩⟩, ⟨.polynomial 58, [87, 47, 30], ⟨137, true, (400803/1000000)⟩⟩, ⟨.polynomial 60, [81, 50, 31], ⟨146, true, (443117/1000000)⟩⟩, ⟨.polynomial 62, [58, 23, 79], ⟨489, true, (423797/1000000)⟩⟩, ⟨.polynomial 67, [9], ⟨123, true, (493019/1000000)⟩⟩]
def state84 : List Endpoint := [⟨123, true, (493019/1000000)⟩, ⟨489, true, (423797/1000000)⟩, ⟨146, true, (443117/1000000)⟩, ⟨137, true, (400803/1000000)⟩, ⟨135, true, (744871/1000000)⟩, ⟨278, true, (446917/1000000)⟩, ⟨258, true, (119789/200000)⟩, ⟨248, true, (222157/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 94, 99, 33, 13, 7, 86], ⟨478, true, (209789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 29, 56, 39, 99, 45, 84], ⟨169, true, (248589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [81, 25, 101, 17, 38, 80], ⟨78, false, (280813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 26, 102, 18, 101, 47, 86], ⟨179, true, (25739/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [20, 55, 62, 42, 17, 96, 3], ⟨468, true, (209491/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 59, 63, 104, 18, 91, 0], ⟨478, true, (42393/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [18, 60, 64, 105, 17, 33], ⟨578, true, (217853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 63, 104, 65, 108, 94, 93], ⟨456, true, (28843/200000)⟩⟩]
def state85 : List Endpoint := [⟨456, true, (28843/200000)⟩, ⟨578, true, (217853/1000000)⟩, ⟨478, true, (42393/200000)⟩, ⟨468, true, (209491/1000000)⟩, ⟨179, true, (25739/200000)⟩, ⟨78, false, (280813/500000)⟩, ⟨169, true, (248589/1000000)⟩, ⟨478, true, (209789/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [85, 49, 103, 50, 41, 23, 108], ⟨67, true, (52091/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [84, 97, 38, 51, 16, 101, 10], ⟨468, true, (3391/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [85, 98, 39, 52, 15, 62, 91], ⟨678, true, (158831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [85, 95, 33, 42, 11, 80], ⟨137, false, (122911/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [85, 2, 33, 107, 29, 113, 23], ⟨56, true, (103261/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [86, 3, 34, 108, 107, 100, 6], ⟨567, true, (110593/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [86, 51, 36, 108, 109, 6, 16], ⟨467, true, (38741/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [86, 97, 36, 50, 35, 11, 96], ⟨679, true, (58959/500000)⟩⟩]
def state86 : List Endpoint := [⟨679, true, (58959/500000)⟩, ⟨467, true, (38741/250000)⟩, ⟨567, true, (110593/1000000)⟩, ⟨56, true, (103261/250000)⟩, ⟨137, false, (122911/250000)⟩, ⟨678, true, (158831/1000000)⟩, ⟨468, true, (3391/15625)⟩, ⟨67, true, (52091/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨679, true, (58959/500000)⟩, ⟨467, true, (38741/250000)⟩, ⟨567, true, (110593/1000000)⟩, ⟨56, true, (103261/250000)⟩, ⟨137, false, (122911/250000)⟩, ⟨678, true, (158831/1000000)⟩, ⟨468, true, (3391/15625)⟩, ⟨67, true, (52091/250000)⟩, ⟨456, true, (28843/200000)⟩, ⟨578, true, (217853/1000000)⟩, ⟨478, true, (42393/200000)⟩, ⟨169, true, (248589/1000000)⟩, ⟨123, true, (493019/1000000)⟩, ⟨137, true, (400803/1000000)⟩, ⟨135, true, (744871/1000000)⟩, ⟨258, true, (119789/200000)⟩, ⟨124, true, (85527/125000)⟩, ⟨237, true, (442539/1000000)⟩, ⟨14, true, (195021/500000)⟩, ⟨37, true, (457519/1000000)⟩, ⟨37, false, (35819/62500)⟩, ⟨25, true, (474127/1000000)⟩, ⟨23, true, (139311/1000000)⟩, ⟨379, true, (157397/1000000)⟩, ⟨279, true, (258189/1000000)⟩, ⟨357, true, (210391/1000000)⟩, ⟨347, true, (68747/250000)⟩, ⟨479, true, (7887/62500)⟩, ⟨46, true, (60953/250000)⟩, ⟨568, true, (276551/1000000)⟩, ⟨267, true, (37421/250000)⟩, ⟨247, true, (239539/1000000)⟩, ⟨256, true, (35961/200000)⟩, ⟨27, true, (288127/1000000)⟩, ⟨167, true, (6203/31250)⟩, ⟨157, true, (14133/100000)⟩, ⟨13, true, (145229/500000)⟩, ⟨569, true, (361707/1000000)⟩, ⟨134, true, (383889/500000)⟩, ⟨367, true, (109307/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 19, 20, 22, 24, 25, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 53, 56, 59, 66, 67, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 56, 13, 26, 36, 18], ⟨17, true, (209177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [43, 57, 14, 27, 13, 17], ⟨127, true, (365189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [44, 58, 15, 28, 44], ⟨347, false, (95673/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [45, 59, 16, 29, 45], ⟨147, false, (3136/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [45, 39, 17, 29, 45], ⟨157, false, (265301/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 39, 44, 68, 41, 24], ⟨36, true, (75561/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,7, false⟩, [10, 40, 45, 69, 26, 5], ⟨67, false, (290771/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 41, 46, 70, 19, 24], ⟨236, true, (193323/1000000)⟩⟩]
def state87 : List Endpoint := [⟨236, true, (193323/1000000)⟩, ⟨67, false, (290771/1000000)⟩, ⟨36, true, (75561/500000)⟩, ⟨157, false, (265301/1000000)⟩, ⟨147, false, (3136/15625)⟩, ⟨347, false, (95673/250000)⟩, ⟨127, true, (365189/1000000)⟩, ⟨17, true, (209177/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 42, 47, 71, 46, 34], ⟨346, true, (55679/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 43, 48, 72, 23, 34], ⟨356, true, (51351/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 44, 49, 73, 52, 6], ⟨146, false, (553791/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [15, 45, 50, 74, 52, 6], ⟨156, false, (56601/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [1, 46, 13, 68, 76, 74, 73], ⟨378, true, (145047/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 47, 14, 69, 70, 68, 50], ⟨579, true, (34531/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 67, 41, 24, 5, 75, 74], ⟨367, true, (110533/1000000)⟩⟩, ⟨.polynomial 71, [0, 16], ⟨134, true, (772347/1000000)⟩⟩]
def state88 : List Endpoint := [⟨134, true, (772347/1000000)⟩, ⟨367, true, (110533/1000000)⟩, ⟨579, true, (34531/250000)⟩, ⟨378, true, (145047/1000000)⟩, ⟨156, false, (56601/100000)⟩, ⟨146, false, (553791/1000000)⟩, ⟨356, true, (51351/250000)⟩, ⟨346, true, (55679/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 141, [10, 44, 7], ⟨34, true, (12353/20000)⟩⟩, ⟨.polynomial 128, [11, 20, 7], ⟨35, true, (76957/100000)⟩⟩, ⟨.polynomial 134, [12, 25, 3], ⟨37, true, (470019/1000000)⟩⟩, ⟨.polynomial 74, [90, 18, 75], ⟨14, true, (395177/1000000)⟩⟩, ⟨.polynomial 105, [23, 89, 49], ⟨58, true, (156519/200000)⟩⟩, ⟨.polynomial 105, [71, 24, 90], ⟨568, false, (370451/1000000)⟩⟩, ⟨.polynomial 107, [14, 89, 13], ⟨234, true, (509039/1000000)⟩⟩, ⟨.polynomial 76, [15, 55, 13], ⟨235, true, (144633/250000)⟩⟩]
def state89 : List Endpoint := [⟨235, true, (144633/250000)⟩, ⟨234, true, (509039/1000000)⟩, ⟨568, false, (370451/1000000)⟩, ⟨58, true, (156519/200000)⟩, ⟨14, true, (395177/1000000)⟩, ⟨37, true, (470019/1000000)⟩, ⟨35, true, (76957/100000)⟩, ⟨34, true, (12353/20000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 108, [16, 54, 9], ⟨237, true, (22677/50000)⟩⟩, ⟨.polynomial 122, [56, 23, 81], ⟨124, true, (10902/15625)⟩⟩, ⟨.polynomial 79, [92, 50, 12], ⟨259, true, (489313/1000000)⟩⟩, ⟨.polynomial 135, [52, 40, 62], ⟨135, true, (188131/250000)⟩⟩, ⟨.polynomial 80, [53, 51, 14], ⟨359, true, (63239/125000)⟩⟩, ⟨.polynomial 129, [92, 14, 63], ⟨137, true, (402029/1000000)⟩⟩, ⟨.polynomial 81, [93, 90, 41], ⟨139, true, (434589/1000000)⟩⟩, ⟨.polynomial 84, [33, 17, 31], ⟨569, true, (73327/200000)⟩⟩]
def state90 : List Endpoint := [⟨569, true, (73327/200000)⟩, ⟨139, true, (434589/1000000)⟩, ⟨137, true, (402029/1000000)⟩, ⟨359, true, (63239/125000)⟩, ⟨135, true, (188131/250000)⟩, ⟨259, true, (489313/1000000)⟩, ⟨124, true, (10902/15625)⟩, ⟨237, true, (22677/50000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 85, [41, 18, 85], ⟨589, true, (448977/1000000)⟩⟩, ⟨.polynomial 136, [69, 18, 14, 96, 37], ⟨36, true, (154211/1000000)⟩⟩, ⟨.polynomial 109, [46, 19, 9, 97, 38], ⟨236, true, (98317/500000)⟩⟩, ⟨.polynomial 86, [19, 20, 61, 98, 39], ⟨346, true, (112829/500000)⟩⟩, ⟨.polynomial 112, [57, 101, 108, 12, 87], ⟨245, true, (250963/1000000)⟩⟩, ⟨.polynomial 12, [110, 21, 17, 49, 83], ⟨13, true, (38029/125000)⟩⟩, ⟨.polynomial 87, [0, 94, 18, 8, 80], ⟨17, true, (213539/1000000)⟩⟩, ⟨.polynomial 137, [5, 41, 42, 24, 32], ⟨356, true, (107833/500000)⟩⟩]
def state91 : List Endpoint := [⟨356, true, (107833/500000)⟩, ⟨17, true, (213539/1000000)⟩, ⟨13, true, (38029/125000)⟩, ⟨245, true, (250963/1000000)⟩, ⟨346, true, (112829/500000)⟩, ⟨236, true, (98317/500000)⟩, ⟨36, true, (154211/1000000)⟩, ⟨589, true, (448977/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨356, true, (107833/500000)⟩, ⟨17, true, (213539/1000000)⟩, ⟨13, true, (38029/125000)⟩, ⟨245, true, (250963/1000000)⟩, ⟨346, true, (112829/500000)⟩, ⟨236, true, (98317/500000)⟩, ⟨589, true, (448977/1000000)⟩, ⟨569, true, (73327/200000)⟩, ⟨139, true, (434589/1000000)⟩, ⟨137, true, (402029/1000000)⟩, ⟨359, true, (63239/125000)⟩, ⟨135, true, (188131/250000)⟩, ⟨259, true, (489313/1000000)⟩, ⟨124, true, (10902/15625)⟩, ⟨237, true, (22677/50000)⟩, ⟨235, true, (144633/250000)⟩, ⟨234, true, (509039/1000000)⟩, ⟨568, false, (370451/1000000)⟩, ⟨58, true, (156519/200000)⟩, ⟨37, true, (470019/1000000)⟩, ⟨35, true, (76957/100000)⟩, ⟨34, true, (12353/20000)⟩, ⟨134, true, (772347/1000000)⟩, ⟨367, true, (110533/1000000)⟩, ⟨378, true, (145047/1000000)⟩, ⟨156, false, (56601/100000)⟩, ⟨67, false, (290771/1000000)⟩, ⟨347, false, (95673/250000)⟩, ⟨467, true, (38741/250000)⟩, ⟨567, true, (110593/1000000)⟩, ⟨56, true, (103261/250000)⟩, ⟨678, true, (158831/1000000)⟩, ⟨468, true, (3391/15625)⟩, ⟨67, true, (52091/250000)⟩, ⟨456, true, (28843/200000)⟩, ⟨478, true, (42393/200000)⟩, ⟨123, true, (493019/1000000)⟩, ⟨258, true, (119789/200000)⟩, ⟨37, false, (35819/62500)⟩, ⟨25, true, (474127/1000000)⟩, ⟨23, true, (139311/1000000)⟩, ⟨247, true, (239539/1000000)⟩, ⟨27, true, (288127/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 33, 37, 41, 42, 43, 45, 46, 47, 48, 50, 52, 55, 60, 61, 62, 71, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 114, [30, 63, 71, 0, 17], ⟨36, true, (78917/500000)⟩⟩, ⟨.polynomial 142, [20, 30, 73, 24, 27], ⟨357, true, (214121/1000000)⟩⟩, ⟨.polynomial 124, [0, 61, 11, 63, 29], ⟨157, true, (149733/1000000)⟩⟩, ⟨.polynomial 22, [68, 44, 26, 16, 12, 72, 55], ⟨167, true, (207257/1000000)⟩⟩, ⟨.polynomial 24, [26, 72, 63, 19, 13, 7, 51], ⟨347, true, (55511/200000)⟩⟩, ⟨.polynomial 26, [26, 73, 72, 47, 79, 19, 59], ⟨247, true, (250503/1000000)⟩⟩, ⟨.polynomial 93, [45, 15, 74, 8, 78, 42, 50], ⟨27, true, (302063/1000000)⟩⟩, ⟨.polynomial 94, [10, 72, 41, 43, 76, 18, 52], ⟨256, true, (93797/500000)⟩⟩]
def state92 : List Endpoint := [⟨256, true, (93797/500000)⟩, ⟨27, true, (302063/1000000)⟩, ⟨247, true, (250503/1000000)⟩, ⟨347, true, (55511/200000)⟩, ⟨167, true, (207257/1000000)⟩, ⟨157, true, (149733/1000000)⟩, ⟨357, true, (214121/1000000)⟩, ⟨36, true, (78917/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 97, [0, 16, 15, 44, 20, 73, 52], ⟨269, true, (8779/25000)⟩⟩, ⟨.polynomial 138, [46, 71, 15, 14, 21, 72, 55], ⟨356, true, (216193/1000000)⟩⟩, ⟨.polynomial 28, [40, 34, 81, 8, 28, 33, 48], ⟨568, true, (14511/50000)⟩⟩, ⟨.polynomial 31, [51, 45, 31, 80, 50, 15, 62], ⟨46, true, (263817/1000000)⟩⟩, ⟨.polynomial 99, [70, 7, 20, 73, 22, 71, 56], ⟨479, true, (129241/1000000)⟩⟩, ⟨.polynomial 126, [35, 42, 72, 3, 22, 47, 38], ⟨347, true, (57773/200000)⟩⟩, ⟨.polynomial 116, [30, 11, 36, 82, 50, 75, 63], ⟨357, true, (221221/1000000)⟩⟩, ⟨.polynomial 130, [55, 12, 30, 16, 54, 24, 69], ⟨127, true, (382217/1000000)⟩⟩]
def state93 : List Endpoint := [⟨127, true, (382217/1000000)⟩, ⟨357, true, (221221/1000000)⟩, ⟨347, true, (57773/200000)⟩, ⟨479, true, (129241/1000000)⟩, ⟨46, true, (263817/1000000)⟩, ⟨568, true, (14511/50000)⟩, ⟨356, true, (216193/1000000)⟩, ⟨269, true, (8779/25000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨127, true, (382217/1000000)⟩, ⟨357, true, (221221/1000000)⟩, ⟨347, true, (57773/200000)⟩, ⟨479, true, (129241/1000000)⟩, ⟨46, true, (263817/1000000)⟩, ⟨568, true, (14511/50000)⟩, ⟨269, true, (8779/25000)⟩, ⟨27, true, (302063/1000000)⟩, ⟨247, true, (250503/1000000)⟩, ⟨167, true, (207257/1000000)⟩, ⟨157, true, (149733/1000000)⟩, ⟨36, true, (78917/500000)⟩, ⟨17, true, (213539/1000000)⟩, ⟨13, true, (38029/125000)⟩, ⟨346, true, (112829/500000)⟩, ⟨236, true, (98317/500000)⟩, ⟨137, true, (402029/1000000)⟩, ⟨237, true, (22677/50000)⟩, ⟨367, true, (110533/1000000)⟩, ⟨467, true, (38741/250000)⟩, ⟨567, true, (110593/1000000)⟩, ⟨56, true, (103261/250000)⟩, ⟨678, true, (158831/1000000)⟩, ⟨468, true, (3391/15625)⟩, ⟨67, true, (52091/250000)⟩, ⟨478, true, (42393/200000)⟩, ⟨37, false, (35819/62500)⟩, ⟨23, true, (139311/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 15, 17, 18, 20, 21, 25, 30, 39, 44, 45, 46, 47, 48, 49, 51, 54, 56, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 131, [27, 22, 17, 52, 7, 45, 26], ⟨268, true, (161223/1000000)⟩⟩, ⟨.polynomial 41, [8, 54, 50], ⟨25, true, (488063/1000000)⟩⟩, ⟨.polynomial 117, [39, 55, 3], ⟨37, false, (281137/500000)⟩⟩, ⟨.polynomial 42, [0, 27, 21], ⟨36, false, (243377/1000000)⟩⟩, ⟨.polynomial 42, [15, 28, 22], ⟨37, true, (476731/1000000)⟩⟩, ⟨.polynomial 43, [59, 17, 46], ⟨14, true, (399539/1000000)⟩⟩, ⟨.polynomial 44, [10, 58, 29], ⟨48, true, (573841/1000000)⟩⟩, ⟨.polynomial 118, [43, 59, 12], ⟨56, false, (19731/40000)⟩⟩]
def state94 : List Endpoint := [⟨56, false, (19731/40000)⟩, ⟨48, true, (573841/1000000)⟩, ⟨14, true, (399539/1000000)⟩, ⟨37, true, (476731/1000000)⟩, ⟨36, false, (243377/1000000)⟩, ⟨37, false, (281137/500000)⟩, ⟨25, true, (488063/1000000)⟩, ⟨268, true, (161223/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 118, [29, 44, 13], ⟨68, false, (173231/1000000)⟩⟩, ⟨.polynomial 118, [30, 61, 14], ⟨58, true, (99533/125000)⟩⟩, ⟨.polynomial 51, [60, 9, 33], ⟨248, true, (471247/1000000)⟩⟩, ⟨.polynomial 143, [13, 27, 52], ⟨134, true, (391947/500000)⟩⟩, ⟨.polynomial 58, [59, 30, 21], ⟨137, true, (41079/100000)⟩⟩, ⟨.polynomial 60, [54, 32, 22], ⟨146, true, (455221/1000000)⟩⟩, ⟨.polynomial 62, [39, 17, 53], ⟨489, true, (217103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 64, 68, 22, 8, 4, 57], ⟨478, true, (108907/500000)⟩⟩]
def state95 : List Endpoint := [⟨478, true, (108907/500000)⟩, ⟨489, true, (217103/500000)⟩, ⟨146, true, (455221/1000000)⟩, ⟨137, true, (41079/100000)⟩, ⟨134, true, (391947/500000)⟩, ⟨248, true, (471247/1000000)⟩, ⟨58, true, (99533/125000)⟩, ⟨68, false, (173231/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [53, 17, 69, 11, 29, 45], ⟨137, false, (485487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [14, 35, 41, 28, 30, 0], ⟨136, false, (75167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 36, 42, 29, 11, 66, 2], ⟨468, true, (1391/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [11, 39, 43, 72, 56, 15], ⟨37, false, (280309/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [12, 40, 44, 73, 56, 11], ⟨78, false, (547393/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [13, 41, 45, 74, 34, 50, 3], ⟨137, false, (474867/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [14, 42, 46, 75, 15, 64, 3], ⟨478, true, (225231/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [15, 43, 47, 76, 13, 28], ⟨578, true, (5831/25000)⟩⟩]
def state96 : List Endpoint := [⟨578, true, (5831/25000)⟩, ⟨478, true, (225231/1000000)⟩, ⟨137, false, (474867/1000000)⟩, ⟨78, false, (547393/1000000)⟩, ⟨37, false, (280309/500000)⟩, ⟨468, true, (1391/6250)⟩, ⟨136, false, (75167/500000)⟩, ⟨137, false, (485487/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [3, 46, 76, 48, 79, 67, 66], ⟨456, true, (146969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 39, 75, 40, 32, 20, 79], ⟨67, true, (218553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [60, 70, 32, 41, 15, 74, 11], ⟨468, true, (114409/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 68, 27, 35, 78, 75, 73], ⟨378, true, (146159/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [60, 1, 27, 78, 26, 83, 18], ⟨56, true, (42437/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [61, 2, 28, 79, 78, 72, 5], ⟨567, true, (112761/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 40, 30, 79, 80, 5, 16], ⟨467, true, (159549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 72, 18, 33, 44, 25], ⟨17, true, (219533/1000000)⟩⟩]
def state97 : List Endpoint := [⟨17, true, (219533/1000000)⟩, ⟨467, true, (159549/1000000)⟩, ⟨567, true, (112761/1000000)⟩, ⟨56, true, (42437/100000)⟩, ⟨378, true, (146159/1000000)⟩, ⟨468, true, (114409/500000)⟩, ⟨67, true, (218553/1000000)⟩, ⟨456, true, (146969/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨17, true, (219533/1000000)⟩, ⟨467, true, (159549/1000000)⟩, ⟨567, true, (112761/1000000)⟩, ⟨56, true, (42437/100000)⟩, ⟨378, true, (146159/1000000)⟩, ⟨67, true, (218553/1000000)⟩, ⟨478, true, (225231/1000000)⟩, ⟨137, false, (474867/1000000)⟩, ⟨37, false, (280309/500000)⟩, ⟨137, true, (41079/100000)⟩, ⟨134, true, (391947/500000)⟩, ⟨37, true, (476731/1000000)⟩, ⟨347, true, (57773/200000)⟩, ⟨479, true, (129241/1000000)⟩, ⟨167, true, (207257/1000000)⟩, ⟨13, true, (38029/125000)⟩, ⟨367, true, (110533/1000000)⟩, ⟨489, false, (21673618141/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 6, 9, 10, 12, 19, 20, 27, 34, 35, 41, 45, 50, 60, 62, 68, 69, 71, 72, 73, 76, 78, 79, 80, 84, 85] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [18, 23, 9, 12, 18], ⟨147, false, (4421/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 15, 17, 27, 16, 12], ⟨36, true, (164179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,7, false⟩, [9, 16, 18, 28, 10, 2], ⟨67, false, (16827/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 17, 19, 29, 13, 15], ⟨346, true, (59759/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [11, 18, 20, 30, 29, 8], ⟨368, true, (46783/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 19, 21, 31, 23, 4], ⟨146, false, (535453/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 20, 7, 29, 33, 31, 1], ⟨378, true, (3713/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [24, 28, 20, 13, 3, 2, 31], ⟨367, true, (22569/200000)⟩⟩]
def state98 : List Endpoint := [⟨367, true, (22569/200000)⟩, ⟨378, true, (3713/25000)⟩, ⟨146, false, (535453/1000000)⟩, ⟨368, true, (46783/500000)⟩, ⟨346, true, (59759/250000)⟩, ⟨67, false, (16827/62500)⟩, ⟨36, true, (164179/1000000)⟩, ⟨147, false, (4421/25000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 128, [28, 6, 11], ⟨356, false, (143973/500000)⟩⟩, ⟨.polynomial 134, [7, 14, 1], ⟨37, true, (495577/1000000)⟩⟩, ⟨.polynomial 105, [29, 13, 38], ⟨568, false, (2873/8000)⟩⟩, ⟨.polynomial 144, [37, 6, 33], ⟨138, true, (139783/500000)⟩⟩, ⟨.polynomial 136, [27, 4, 2, 38, 19], ⟨36, true, (21169/125000)⟩⟩, ⟨.polynomial 145, [39, 6, 1, 5, 20], ⟨368, true, (95521/1000000)⟩⟩, ⟨.polynomial 137, [1, 16, 17, 6, 5], ⟨67, true, (58157/250000)⟩⟩, ⟨.polynomial 137, [2, 17, 18, 7, 12], ⟨356, true, (248797/1000000)⟩⟩]
def state99 : List Endpoint := [⟨356, true, (248797/1000000)⟩, ⟨67, true, (58157/250000)⟩, ⟨368, true, (95521/1000000)⟩, ⟨36, true, (21169/125000)⟩, ⟨138, true, (139783/500000)⟩, ⟨568, false, (2873/8000)⟩, ⟨37, true, (495577/1000000)⟩, ⟨356, false, (143973/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨356, true, (248797/1000000)⟩, ⟨67, true, (58157/250000)⟩, ⟨368, true, (95521/1000000)⟩, ⟨568, false, (2873/8000)⟩, ⟨37, true, (495577/1000000)⟩, ⟨367, true, (22569/200000)⟩, ⟨67, false, (16827/62500)⟩, ⟨567, true, (112761/1000000)⟩, ⟨56, true, (42437/100000)⟩, ⟨35, false, (220/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 5, 6, 8, 13, 18, 19, 36, 44, 45] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 114, [8, 2, 10, 0, 3], ⟨36, true, (22163/125000)⟩⟩, ⟨.polynomial 142, [5, 8, 12, 6, 7], ⟨357, true, (246539/1000000)⟩⟩, ⟨.polynomial 117, [11, 13, 0], ⟨37, false, (134239/250000)⟩⟩, ⟨.polynomial 45, [14, 4, 10], ⟨56, true, (438389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,7, true⟩, [13, 4, 0, 3, 1, 2], ⟨367, false, (1099/10000)⟩⟩]
def state100 : List Endpoint := [⟨367, false, (1099/10000)⟩, ⟨56, true, (438389/1000000)⟩, ⟨37, false, (134239/250000)⟩, ⟨357, true, (246539/1000000)⟩, ⟨36, true, (22163/125000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR hQRS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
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
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 10) (u := 0) (low := (22569/200000)) (high := (1099/10000))
    hstate100 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmpmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmmpmpm
