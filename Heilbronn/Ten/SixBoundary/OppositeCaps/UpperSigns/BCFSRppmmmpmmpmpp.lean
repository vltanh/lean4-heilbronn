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

/-! The scalar contradiction of the BC/FS route Rppmmmpmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmmpmpp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((18834112950453/31375000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((79795139802653/125500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨689, false, (6291502694441/12550000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨149, false, (210821/500000)⟩, ⟨389, false, (18689242200453/31375000000000)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25709054921/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (38492526495709/62750000000000)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (17011781487/40000000000)⟩, ⟨28, false, (15843771/31375000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (41807199197347/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1136667741/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨245, true, (5791445079/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (16211085561/125000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25221050225811/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5660101799/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (6291502694441/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((6291502694441/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (210821/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((210821/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (18689242200453/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((18689242200453/31375000000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25709054921/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25709054921/31500500000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (38492526495709/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((38492526495709/62750000000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (17011781487/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((17011781487/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (15843771/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((15843771/31375000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1136667741/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1136667741/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (1,[69, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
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
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 2 3 4 5 1
def clause : Clause := [[(1,[345, 12]), (-1,[145, 23]), (1,[135, 24]), (-1,[134, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,0,2,4,6⟩
def clause : Clause := [[(-1,[25, 456]), (-1,[45, 256]), (1,[56, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(1,[67, 259]), (-1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 7 9 2 5 6 8
def clause : Clause := [[(-1,[256, 789]), (1,[568, 279]), (-1,[268, 579]), (-1,[258, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (1,[67, 569]), (-1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 7 2 4 5 6
def clause : Clause := [[(1,[245, 67]), (-1,[456, 27]), (-1,[256, 47]), (-1,[246, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 8 5 6 7 9
def clause : Clause := [[(-1,[567, 89]), (-1,[679, 58]), (-1,[579, 68]), (1,[569, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 4 5 6 8
def clause : Clause := [[(-1,[456, 789]), (1,[568, 479]), (-1,[468, 579]), (-1,[458, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,2,5,8)
def clause : Clause := [[(-1,[25]), (1,[58]), (1,[28]), (-1,[258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(1,[26]), (1,[67]), (-1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(1,[26]), (-1,[68]), (-1,[28]), (1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (0,4,8,9)
def clause : Clause := [[(-1,[48]), (1,[89]), (-1,[49]), (1,[489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.supportQuad (8,9,6,3) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C158

namespace C159
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨0,5,6,7,9⟩
def clause : Clause := [[(-1,[56, 79]), (1,[57, 69]), (1,[59, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [[(1,[235, 267]), (-1,[236, 257]), (-1,[237, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(-1,[26, 368]), (1,[36, 268]), (-1,[68, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause]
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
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
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (8,9,6,3) [7] true 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 76, 31], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [9, 54, 41], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [95, 82, 93, 87, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [93, 78, 0, 80, 22], ⟨29, true, (19693/200000)⟩⟩, ⟨.polynomial 4, [91, 80, 89, 86, 24], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [85, 82, 84, 83, 23], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [88, 81, 85, 82, 26], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 7, [74, 68, 73, 69, 20], ⟨269, true, (148639/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (148639/1000000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨29, true, (19693/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 60, 66, 64, 16], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [68, 57, 66, 63, 13], ⟨346, true, (30047/200000)⟩⟩, ⟨.polynomial 10, [66, 58, 65, 64, 14], ⟨356, true, (142319/1000000)⟩⟩, ⟨.polynomial 11, [98, 76, 92, 85, 40], ⟨357, true, (35341/250000)⟩⟩, ⟨.polynomial 12, [99, 49, 6, 67, 18], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 13, [93, 54, 0, 55, 36], ⟨589, true, (121361/1000000)⟩⟩, ⟨.polynomial 14, [87, 54, 82, 67, 22], ⟨127, true, (197859/1000000)⟩⟩, ⟨.polynomial 15, [71, 55, 68, 60, 23], ⟨157, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨589, true, (121361/1000000)⟩, ⟨59, true, (53249/500000)⟩, ⟨357, true, (35341/250000)⟩, ⟨356, true, (142319/1000000)⟩, ⟨346, true, (30047/200000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 53, 67, 61, 22], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 17, [103, 57, 100, 70, 15], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [15, 64, 93, 88, 27], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 19, [16, 50, 95, 80, 37], ⟨268, true, (53249/500000)⟩⟩, ⟨.polynomial 20, [100, 51, 96, 6, 38], ⟨568, true, (116893/500000)⟩⟩, ⟨.polynomial 21, [13, 51, 82, 53, 21], ⟨279, true, (156319/1000000)⟩⟩, ⟨.polynomial 22, [6, 115, 75, 113, 10, 112, 28], ⟨27, true, (115793/1000000)⟩⟩, ⟨.polynomial 23, [92, 109, 66, 116, 88, 111, 48], ⟨247, true, (27759/250000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (27759/250000)⟩, ⟨27, true, (115793/1000000)⟩, ⟨279, true, (156319/1000000)⟩, ⟨568, true, (116893/500000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 100, 68, 21, 91, 104, 46], ⟨256, true, (30293/250000)⟩⟩, ⟨.polynomial 25, [92, 100, 64, 22, 91, 101, 47], ⟨269, true, (168533/1000000)⟩⟩, ⟨.polynomial 26, [59, 118, 102, 94, 104, 93, 39], ⟨16, true, (14613/100000)⟩⟩, ⟨.polynomial 27, [103, 93, 58, 119, 102, 94, 26], ⟨248, true, (146911/500000)⟩⟩, ⟨.polynomial 28, [82, 4, 78, 96, 81, 95, 45], ⟨167, true, (136457/1000000)⟩⟩, ⟨.polynomial 29, [83, 95, 77, 97, 80, 96, 46], ⟨169, true, (85829/500000)⟩⟩, ⟨.polynomial 30, [106, 94, 61, 121, 105, 5, 29], ⟨258, true, (186207/500000)⟩⟩, ⟨.polynomial 31, [61, 105, 77, 96, 78, 0, 41], ⟨378, true, (114913/1000000)⟩⟩]
def state3 : List Endpoint := [⟨378, true, (114913/1000000)⟩, ⟨258, true, (186207/500000)⟩, ⟨169, true, (85829/500000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨248, true, (146911/500000)⟩, ⟨16, true, (14613/100000)⟩, ⟨269, true, (168533/1000000)⟩, ⟨256, true, (30293/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 7, 63, 97, 64, 1, 42], ⟨678, true, (4771/50000)⟩⟩, ⟨.polynomial 33, [117, 13, 75, 122, 113, 100, 55], ⟨256, true, (6833/50000)⟩⟩, ⟨.polynomial 34, [122, 99, 94, 11, 118, 105, 59], ⟨247, true, (36943/250000)⟩⟩, ⟨.polynomial 35, [102, 81, 15, 92, 7, 83, 50], ⟨468, true, (117863/1000000)⟩⟩, ⟨.polynomial 36, [112, 77, 67, 120, 29, 78, 54], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 37, [130, 0, 124, 104, 128, 27, 53], ⟨46, true, (156591/1000000)⟩⟩, ⟨.polynomial 38, [114, 72, 69, 119, 113, 74, 37], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 39, [36, 71, 114, 102, 35, 6, 48], ⟨67, true, (9531/100000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (9531/100000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨46, true, (156591/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (117863/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (6833/50000)⟩, ⟨678, true, (4771/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (9531/100000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨46, true, (156591/1000000)⟩, ⟨468, true, (117863/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (6833/50000)⟩, ⟨378, true, (114913/1000000)⟩, ⟨169, true, (85829/500000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨16, true, (14613/100000)⟩, ⟨269, true, (168533/1000000)⟩, ⟨27, true, (115793/1000000)⟩, ⟨279, true, (156319/1000000)⟩, ⟨568, true, (116893/500000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨356, true, (142319/1000000)⟩, ⟨346, true, (30047/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨689, false, (6291502694441/12550000000000)⟩, ⟨568, false, (5972380859/12600200000)⟩, ⟨149, false, (210821/500000)⟩, ⟨389, false, (18689242200453/31375000000000)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25709054921/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (17011781487/40000000000)⟩, ⟨28, false, (15843771/31375000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨25, false, (80333789776317/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 8, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 85, 87, 88, 89, 90, 94, 96, 98, 99, 100, 101, 103, 105, 107, 108, 110, 111, 112, 115, 116, 117, 120, 121, 122, 123, 124, 127, 129, 130, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22, 0, 84, 67, 15, 57, 47], ⟨678, true, (48609/500000)⟩⟩, ⟨.polynomial 41, [73, 9, 64, 68, 72, 58, 32], ⟨467, true, (105969/1000000)⟩⟩, ⟨.polynomial 42, [88, 54, 84, 57, 86, 55, 28], ⟨79, true, (41831/200000)⟩⟩, ⟨.polynomial 43, [14, 88, 78], ⟨25, true, (301793/1000000)⟩⟩, ⟨.polynomial 44, [27, 4, 71], ⟨37, true, (291549/1000000)⟩⟩, ⟨.polynomial 45, [92, 21, 65], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 46, [8, 88, 9], ⟨48, true, (183727/500000)⟩⟩, ⟨.polynomial 47, [92, 7, 64], ⟨56, true, (28131/100000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (28131/100000)⟩, ⟨48, true, (183727/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (291549/1000000)⟩, ⟨25, true, (301793/1000000)⟩, ⟨79, true, (41831/200000)⟩, ⟨467, true, (105969/1000000)⟩, ⟨678, true, (48609/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [51, 90, 21], ⟨56, false, (549709/1000000)⟩⟩, ⟨.polynomial 49, [18, 91, 63], ⟨18, true, (33213/100000)⟩⟩, ⟨.polynomial 50, [10, 92, 9], ⟨78, true, (35691/125000)⟩⟩, ⟨.polynomial 51, [8, 53, 63], ⟨78, false, (28717/50000)⟩⟩, ⟨.polynomial 52, [92, 88, 33], ⟨234, true, (67247/200000)⟩⟩, ⟨.polynomial 53, [93, 18, 33], ⟨235, true, (371979/1000000)⟩⟩, ⟨.polynomial 54, [90, 28, 17], ⟨248, true, (317361/1000000)⟩⟩, ⟨.polynomial 55, [89, 29, 14], ⟨278, true, (74179/250000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (74179/250000)⟩, ⟨248, true, (317361/1000000)⟩, ⟨235, true, (371979/1000000)⟩, ⟨234, true, (67247/200000)⟩, ⟨78, false, (28717/50000)⟩, ⟨78, true, (35691/125000)⟩, ⟨18, true, (33213/100000)⟩, ⟨56, false, (549709/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [84, 83, 24], ⟨137, true, (322457/1000000)⟩⟩, ⟨.polynomial 57, [85, 82, 24], ⟨139, true, (178829/500000)⟩⟩, ⟨.polynomial 58, [24, 82, 70], ⟨389, true, (300913/1000000)⟩⟩, ⟨.polynomial 59, [79, 17, 27], ⟨146, true, (167713/500000)⟩⟩, ⟨.polynomial 60, [38, 77, 28], ⟨156, true, (342407/1000000)⟩⟩, ⟨.polynomial 61, [20, 74, 73], ⟨689, true, (141609/500000)⟩⟩, ⟨.polynomial 62, [78, 13], ⟨59, true, (129079/1000000)⟩⟩, ⟨.polynomial 63, [79, 48], ⟨589, true, (142277/1000000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (142277/1000000)⟩, ⟨59, true, (129079/1000000)⟩, ⟨689, true, (141609/500000)⟩, ⟨156, true, (342407/1000000)⟩, ⟨146, true, (167713/500000)⟩, ⟨389, true, (300913/1000000)⟩, ⟨139, true, (178829/500000)⟩, ⟨137, true, (322457/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [11], ⟨123, true, (67247/200000)⟩⟩, ⟨.polynomial 65, [96], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 66, [95], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [78, 102, 112, 38, 119, 74], ⟨37, false, (121659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 103, 113, 39, 117, 14], ⟨357, true, (154873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 104, 114, 40, 22, 14, 91], ⟨478, true, (165471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 50, 22, 53, 113, 12, 88], ⟨169, true, (177941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 98, 31, 54, 24, 101, 1], ⟨468, true, (147259/1000000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (147259/1000000)⟩, ⟨169, true, (177941/1000000)⟩, ⟨478, true, (165471/1000000)⟩, ⟨357, true, (154873/1000000)⟩, ⟨37, false, (121659/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [76, 91, 29, 119, 122, 108, 42], ⟨267, true, (101563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [76, 46, 115, 25, 10, 114], ⟨69, true, (118217/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 47, 116, 26, 76, 10], ⟨689, false, (30443/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [23, 34, 117, 35, 127, 114, 113], ⟨236, true, (61559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [78, 14, 2, 118, 79, 13], ⟨56, false, (486581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [79, 15, 3, 119, 79], ⟨69, false, (500277/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [80, 16, 4, 120, 62, 111], ⟨268, true, (21399/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [81, 17, 5, 121, 127, 101, 100], ⟨456, true, (153101/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (153101/1000000)⟩, ⟨268, true, (21399/200000)⟩, ⟨69, false, (500277/1000000)⟩, ⟨56, false, (486581/1000000)⟩, ⟨236, true, (61559/500000)⟩, ⟨689, false, (30443/62500)⟩, ⟨69, true, (118217/500000)⟩, ⟨267, true, (101563/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, true, (153101/1000000)⟩, ⟨268, true, (21399/200000)⟩, ⟨69, false, (500277/1000000)⟩, ⟨56, false, (486581/1000000)⟩, ⟨236, true, (61559/500000)⟩, ⟨689, false, (30443/62500)⟩, ⟨69, true, (118217/500000)⟩, ⟨267, true, (101563/1000000)⟩, ⟨468, true, (147259/1000000)⟩, ⟨169, true, (177941/1000000)⟩, ⟨357, true, (154873/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩, ⟨589, true, (142277/1000000)⟩, ⟨689, true, (141609/500000)⟩, ⟨156, true, (342407/1000000)⟩, ⟨146, true, (167713/500000)⟩, ⟨389, true, (300913/1000000)⟩, ⟨137, true, (322457/1000000)⟩, ⟨278, true, (74179/250000)⟩, ⟨234, true, (67247/200000)⟩, ⟨78, false, (28717/50000)⟩, ⟨78, true, (35691/125000)⟩, ⟨18, true, (33213/100000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (291549/1000000)⟩, ⟨25, true, (301793/1000000)⟩, ⟨79, true, (41831/200000)⟩, ⟨678, true, (48609/500000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨46, true, (156591/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (6833/50000)⟩, ⟨167, true, (136457/1000000)⟩, ⟨269, true, (168533/1000000)⟩, ⟨27, true, (115793/1000000)⟩, ⟨279, true, (156319/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (197859/1000000)⟩, ⟨356, true, (142319/1000000)⟩, ⟨346, true, (30047/200000)⟩, ⟨149, false, (210821/500000)⟩, ⟨389, false, (18689242200453/31375000000000)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨138, false, (18834112950453/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25709054921/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (17011781487/40000000000)⟩, ⟨28, false, (15843771/31375000)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 34, 35, 36, 37, 39, 41, 42, 44, 45, 48, 50, 51, 52, 55, 57, 58, 59, 60, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 122, 123, 124, 125, 127, 128, 129, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [59, 15, 6, 92, 94, 14], ⟨568, true, (47869/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [60, 69, 29, 24, 98, 77, 76], ⟨457, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 45, 91, 6, 29, 100, 99], ⟨56, true, (171333/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 46, 92, 7, 39, 29, 99], ⟨67, true, (63083/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 12, 5, 93, 103, 29, 28], ⟨16, true, (9903/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 13, 6, 94, 93, 3, 35], ⟨567, true, (1731/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 46, 47, 94, 27, 92, 91], ⟨347, true, (108977/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 47, 48, 95, 96, 7, 24], ⟨467, true, (67597/500000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (67597/500000)⟩, ⟨347, true, (108977/500000)⟩, ⟨567, true, (1731/15625)⟩, ⟨16, true, (9903/62500)⟩, ⟨67, true, (63083/500000)⟩, ⟨56, true, (171333/500000)⟩, ⟨457, true, (22547/200000)⟩, ⟨568, true, (47869/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,2, true⟩, [59, 23, 43, 9, 74, 73], ⟨26, false, (332081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [60, 77, 46, 29, 22, 56, 55], ⟨137, false, (526343/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [60, 27, 92, 53, 21, 22], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [61, 85, 30, 4, 24, 101], ⟨127, true, (4969/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 86, 31, 5, 95, 89], ⟨157, true, (119073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [61, 29, 95, 55, 113, 40, 112], ⟨26, true, (115153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 1, 33, 24, 114, 41, 113], ⟨27, true, (169813/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 49, 96, 97, 100, 8], ⟨346, true, (161133/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (161133/1000000)⟩, ⟨27, true, (169813/1000000)⟩, ⟨26, true, (115153/1000000)⟩, ⟨157, true, (119073/1000000)⟩, ⟨127, true, (4969/20000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨137, false, (526343/1000000)⟩, ⟨26, false, (332081/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 50, 97, 98, 99, 26], ⟨356, true, (37497/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [63, 26, 96, 99, 67, 56], ⟨146, false, (603567/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [64, 27, 97, 100, 67, 62], ⟨469, false, (159767/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [65, 28, 98, 101, 67, 91], ⟨156, false, (121297/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 54, 12, 94, 95, 92, 91], ⟨579, true, (121659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,8, false⟩, [2, 90, 94, 13, 105, 101, 39], ⟨378, true, (136983/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 56, 16, 9, 108, 107, 6], ⟨347, true, (235103/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [3, 57, 17, 10, 106, 6], ⟨357, true, (156217/1000000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (156217/1000000)⟩, ⟨347, true, (235103/1000000)⟩, ⟨378, true, (136983/1000000)⟩, ⟨579, true, (121659/1000000)⟩, ⟨156, false, (121297/200000)⟩, ⟨469, false, (159767/250000)⟩, ⟨146, false, (603567/1000000)⟩, ⟨356, true, (37497/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (156217/1000000)⟩, ⟨347, true, (235103/1000000)⟩, ⟨378, true, (136983/1000000)⟩, ⟨579, true, (121659/1000000)⟩, ⟨156, false, (121297/200000)⟩, ⟨356, true, (37497/250000)⟩, ⟨27, true, (169813/1000000)⟩, ⟨26, true, (115153/1000000)⟩, ⟨127, true, (4969/20000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨137, false, (526343/1000000)⟩, ⟨26, false, (332081/1000000)⟩, ⟨467, true, (67597/500000)⟩, ⟨567, true, (1731/15625)⟩, ⟨16, true, (9903/62500)⟩, ⟨67, true, (63083/500000)⟩, ⟨56, true, (171333/500000)⟩, ⟨457, true, (22547/200000)⟩, ⟨568, true, (47869/200000)⟩, ⟨456, true, (153101/1000000)⟩, ⟨268, true, (21399/200000)⟩, ⟨69, false, (500277/1000000)⟩, ⟨56, false, (486581/1000000)⟩, ⟨236, true, (61559/500000)⟩, ⟨689, false, (30443/62500)⟩, ⟨267, true, (101563/1000000)⟩, ⟨468, true, (147259/1000000)⟩, ⟨169, true, (177941/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (67247/200000)⟩, ⟨689, true, (141609/500000)⟩, ⟨137, true, (322457/1000000)⟩, ⟨78, false, (28717/50000)⟩, ⟨18, true, (33213/100000)⟩, ⟨678, true, (48609/500000)⟩, ⟨46, true, (156591/1000000)⟩, ⟨247, true, (36943/250000)⟩, ⟨256, true, (6833/50000)⟩, ⟨269, true, (168533/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨389, false, (18689242200453/31375000000000)⟩, ⟨139, false, (79795139802653/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (36654849/125500000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 37, 39, 43, 46, 48, 53, 55, 56, 57, 59, 62, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [24, 59, 60, 34, 14, 33, 80], ⟨17, true, (151153/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [25, 60, 61, 35, 39, 75], ⟨279, true, (164683/1000000)⟩⟩, ⟨.polynomial 67, [73, 15], ⟨35, true, (355317/500000)⟩⟩, ⟨.polynomial 68, [16, 37], ⟨58, true, (178713/250000)⟩⟩, ⟨.polynomial 69, [19, 64], ⟨89, true, (11344/15625)⟩⟩, ⟨.polynomial 70, [30, 65], ⟨289, true, (701413/1000000)⟩⟩, ⟨.polynomial 71, [77, 18], ⟨134, true, (183761/250000)⟩⟩, ⟨.polynomial 72, [78, 20], ⟨135, true, (355317/500000)⟩⟩]
def state13 : List Endpoint := [⟨135, true, (355317/500000)⟩, ⟨134, true, (183761/250000)⟩, ⟨289, true, (701413/1000000)⟩, ⟨89, true, (11344/15625)⟩, ⟨58, true, (178713/250000)⟩, ⟨35, true, (355317/500000)⟩, ⟨279, true, (164683/1000000)⟩, ⟨17, true, (151153/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [14, 89, 83], ⟨25, true, (355813/1000000)⟩⟩, ⟨.polynomial 74, [91, 90, 26], ⟨45, true, (59747/200000)⟩⟩, ⟨.polynomial 75, [92, 9, 74], ⟨14, true, (337153/1000000)⟩⟩, ⟨.polynomial 76, [46, 90, 37], ⟨48, true, (7937/20000)⟩⟩, ⟨.polynomial 77, [65, 28, 91], ⟨568, false, (440829/1000000)⟩⟩, ⟨.polynomial 78, [27, 92, 74], ⟨18, true, (5382/15625)⟩⟩, ⟨.polynomial 79, [37, 51, 19], ⟨235, true, (204883/500000)⟩⟩, ⟨.polynomial 80, [38, 53, 84], ⟨239, true, (384651/1000000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (384651/1000000)⟩, ⟨235, true, (204883/500000)⟩, ⟨18, true, (5382/15625)⟩, ⟨568, false, (440829/1000000)⟩, ⟨48, true, (7937/20000)⟩, ⟨14, true, (337153/1000000)⟩, ⟨45, true, (59747/200000)⟩, ⟨25, true, (355813/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [52, 14, 79], ⟨249, true, (81091/200000)⟩⟩, ⟨.polynomial 82, [54, 37, 35], ⟨258, true, (483/1000)⟩⟩, ⟨.polynomial 83, [93, 16, 21], ⟨259, true, (189671/500000)⟩⟩, ⟨.polynomial 84, [20, 87, 82], ⟨349, true, (421103/1000000)⟩⟩, ⟨.polynomial 85, [20, 88, 23], ⟨359, true, (92719/250000)⟩⟩, ⟨.polynomial 86, [93, 90, 48], ⟨139, true, (363941/1000000)⟩⟩, ⟨.polynomial 87, [24, 90, 81], ⟨389, true, (322983/1000000)⟩⟩, ⟨.polynomial 88, [36, 26, 83], ⟨569, true, (325443/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (325443/1000000)⟩, ⟨389, true, (322983/1000000)⟩, ⟨139, true, (363941/1000000)⟩, ⟨359, true, (92719/250000)⟩, ⟨349, true, (421103/1000000)⟩, ⟨259, true, (189671/500000)⟩, ⟨258, true, (483/1000)⟩, ⟨249, true, (81091/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [108, 20, 15, 63, 81], ⟨28, true, (119081/1000000)⟩⟩, ⟨.polynomial 4, [22, 104, 64, 41, 78], ⟨36, true, (29259/250000)⟩⟩, ⟨.polynomial 89, [19, 97, 27, 98, 36], ⟨346, true, (21427/125000)⟩⟩, ⟨.polynomial 10, [19, 96, 6, 99, 68], ⟨356, true, (15819/100000)⟩⟩, ⟨.polynomial 90, [19, 94, 18, 10, 81], ⟨245, true, (101187/500000)⟩⟩, ⟨.polynomial 91, [26, 42, 110, 1, 51], ⟨357, true, (19203/100000)⟩⟩, ⟨.polynomial 92, [96, 6, 95, 48, 39], ⟨589, true, (7681/40000)⟩⟩, ⟨.polynomial 93, [114, 24, 20, 60, 80], ⟨13, true, (207327/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (207327/1000000)⟩, ⟨589, true, (7681/40000)⟩, ⟨357, true, (19203/100000)⟩, ⟨245, true, (101187/500000)⟩, ⟨356, true, (15819/100000)⟩, ⟨346, true, (21427/125000)⟩, ⟨36, true, (29259/250000)⟩, ⟨28, true, (119081/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [24, 96, 63, 99, 75], ⟨157, true, (60419/500000)⟩⟩, ⟨.polynomial 18, [8, 10, 28, 111, 77], ⟨38, true, (60457/500000)⟩⟩, ⟨.polynomial 94, [22, 3, 29, 100, 87], ⟨489, true, (20497/125000)⟩⟩, ⟨.polynomial 95, [19, 94, 29, 103, 75], ⟨279, true, (84781/500000)⟩⟩, ⟨.polynomial 96, [103, 120, 29, 27, 64, 94, 78], ⟨24, true, (26191/125000)⟩⟩, ⟨.polynomial 24, [8, 116, 56, 12, 113, 33, 92], ⟨256, true, (17187/125000)⟩⟩, ⟨.polynomial 97, [51, 4, 109, 34, 8, 117, 70], ⟨356, true, (170169/1000000)⟩⟩, ⟨.polynomial 26, [100, 2, 118, 116, 25, 115, 87], ⟨16, true, (79779/500000)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (79779/500000)⟩, ⟨356, true, (170169/1000000)⟩, ⟨256, true, (17187/125000)⟩, ⟨24, true, (26191/125000)⟩, ⟨279, true, (84781/500000)⟩, ⟨489, true, (20497/125000)⟩, ⟨38, true, (60457/500000)⟩, ⟨157, true, (60419/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [112, 76, 111, 117, 71, 116, 91], ⟨167, true, (147757/1000000)⟩⟩, ⟨.polynomial 29, [113, 24, 110, 118, 19, 117, 92], ⟨169, true, (189913/1000000)⟩⟩, ⟨.polynomial 31, [101, 27, 19, 117, 110, 24, 87], ⟨378, true, (75077/500000)⟩⟩, ⟨.polynomial 32, [102, 5, 73, 118, 103, 25, 88], ⟨678, true, (22323/200000)⟩⟩, ⟨.polynomial 98, [35, 75, 119, 12, 125, 73, 86], ⟨27, true, (7543/40000)⟩⟩, ⟨.polynomial 99, [16, 117, 64, 74, 121, 37, 88], ⟨256, true, (31121/200000)⟩⟩, ⟨.polynomial 100, [17, 77, 63, 75, 121, 39, 88], ⟨247, true, (19569/100000)⟩⟩, ⟨.polynomial 101, [1, 78, 60, 76, 122, 119, 89], ⟨267, true, (27403/250000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (27403/250000)⟩, ⟨247, true, (19569/100000)⟩, ⟨256, true, (31121/200000)⟩, ⟨27, true, (7543/40000)⟩, ⟨678, true, (22323/200000)⟩, ⟨378, true, (75077/500000)⟩, ⟨169, true, (189913/1000000)⟩, ⟨167, true, (147757/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨267, true, (27403/250000)⟩, ⟨247, true, (19569/100000)⟩, ⟨256, true, (31121/200000)⟩, ⟨27, true, (7543/40000)⟩, ⟨678, true, (22323/200000)⟩, ⟨378, true, (75077/500000)⟩, ⟨169, true, (189913/1000000)⟩, ⟨167, true, (147757/1000000)⟩, ⟨16, true, (79779/500000)⟩, ⟨356, true, (170169/1000000)⟩, ⟨279, true, (84781/500000)⟩, ⟨489, true, (20497/125000)⟩, ⟨38, true, (60457/500000)⟩, ⟨157, true, (60419/500000)⟩, ⟨13, true, (207327/1000000)⟩, ⟨589, true, (7681/40000)⟩, ⟨346, true, (21427/125000)⟩, ⟨36, true, (29259/250000)⟩, ⟨28, true, (119081/1000000)⟩, ⟨569, true, (325443/1000000)⟩, ⟨389, true, (322983/1000000)⟩, ⟨139, true, (363941/1000000)⟩, ⟨359, true, (92719/250000)⟩, ⟨349, true, (421103/1000000)⟩, ⟨259, true, (189671/500000)⟩, ⟨568, false, (440829/1000000)⟩, ⟨48, true, (7937/20000)⟩, ⟨14, true, (337153/1000000)⟩, ⟨45, true, (59747/200000)⟩, ⟨25, true, (355813/1000000)⟩, ⟨135, true, (355317/500000)⟩, ⟨134, true, (183761/250000)⟩, ⟨289, true, (701413/1000000)⟩, ⟨89, true, (11344/15625)⟩, ⟨58, true, (178713/250000)⟩, ⟨35, true, (355317/500000)⟩, ⟨347, true, (235103/1000000)⟩, ⟨579, true, (121659/1000000)⟩, ⟨156, false, (121297/200000)⟩, ⟨26, true, (115153/1000000)⟩, ⟨127, true, (4969/20000)⟩, ⟨137, false, (526343/1000000)⟩, ⟨26, false, (332081/1000000)⟩, ⟨467, true, (67597/500000)⟩, ⟨567, true, (1731/15625)⟩, ⟨67, true, (63083/500000)⟩, ⟨56, true, (171333/500000)⟩, ⟨457, true, (22547/200000)⟩, ⟨456, true, (153101/1000000)⟩, ⟨69, false, (500277/1000000)⟩, ⟨56, false, (486581/1000000)⟩, ⟨236, true, (61559/500000)⟩, ⟨123, true, (67247/200000)⟩, ⟨689, true, (141609/500000)⟩, ⟨137, true, (322457/1000000)⟩, ⟨46, true, (156591/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (25840398201/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (51982037817/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 49, 51, 52, 55, 56, 58, 59, 60, 61, 63, 64, 65, 67, 69, 70, 71, 77, 78, 79, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [2, 21, 19, 52, 24, 84, 56], ⟨269, true, (45941/200000)⟩⟩, ⟨.polynomial 103, [56, 21, 91, 24, 27, 82, 71], ⟨468, true, (153491/1000000)⟩⟩, ⟨.polynomial 104, [48, 22, 92, 24, 36, 83, 72], ⟨568, true, (4008/15625)⟩⟩, ⟨.polynomial 37, [98, 51, 38, 90, 32, 19, 67], ⟨46, true, (93839/500000)⟩⟩, ⟨.polynomial 105, [79, 40, 25, 51, 26, 80, 60], ⟨479, true, (111107/1000000)⟩⟩, ⟨.polynomial 106, [36, 49, 81, 14, 59, 53, 43], ⟨347, true, (120881/500000)⟩⟩, ⟨.polynomial 38, [96, 43, 59, 98, 39, 50, 55], ⟨578, true, (118019/500000)⟩⟩, ⟨.polynomial 42, [53, 79, 97, 44, 41, 80, 32], ⟨79, true, (124383/500000)⟩⟩]
def state19 : List Endpoint := [⟨79, true, (124383/500000)⟩, ⟨578, true, (118019/500000)⟩, ⟨347, true, (120881/500000)⟩, ⟨479, true, (111107/1000000)⟩, ⟨46, true, (93839/500000)⟩, ⟨568, true, (4008/15625)⟩, ⟨468, true, (153491/1000000)⟩, ⟨269, true, (45941/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [11, 100, 94], ⟨25, true, (14983/40000)⟩⟩, ⟨.polynomial 44, [26, 54, 92], ⟨37, true, (168101/500000)⟩⟩, ⟨.polynomial 46, [6, 100, 8], ⟨48, true, (434169/1000000)⟩⟩, ⟨.polynomial 49, [19, 101, 85], ⟨18, true, (172779/500000)⟩⟩, ⟨.polynomial 50, [57, 102, 16], ⟨78, true, (330781/1000000)⟩⟩, ⟨.polynomial 51, [5, 79, 85], ⟨78, false, (534729/1000000)⟩⟩, ⟨.polynomial 52, [65, 101, 30], ⟨234, true, (193767/500000)⟩⟩, ⟨.polynomial 107, [66, 15, 98], ⟨237, true, (32573/100000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (32573/100000)⟩, ⟨234, true, (193767/500000)⟩, ⟨78, false, (534729/1000000)⟩, ⟨78, true, (330781/1000000)⟩, ⟨18, true, (172779/500000)⟩, ⟨48, true, (434169/1000000)⟩, ⟨37, true, (168101/500000)⟩, ⟨25, true, (14983/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 108, [102, 26, 53], ⟨259, true, (384221/1000000)⟩⟩, ⟨.polynomial 56, [58, 100, 24], ⟨136, false, (142793/500000)⟩⟩, ⟨.polynomial 56, [102, 101, 25], ⟨137, true, (333757/1000000)⟩⟩, ⟨.polynomial 57, [103, 100, 25], ⟨139, true, (375913/1000000)⟩⟩, ⟨.polynomial 58, [25, 100, 92], ⟨389, true, (168077/500000)⟩⟩, ⟨.polynomial 59, [97, 64, 28], ⟨146, true, (375951/1000000)⟩⟩, ⟨.polynomial 109, [65, 17, 95], ⟨469, true, (339301/1000000)⟩⟩, ⟨.polynomial 60, [36, 67, 30], ⟨156, true, (379379/1000000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (379379/1000000)⟩, ⟨469, true, (339301/1000000)⟩, ⟨146, true, (375951/1000000)⟩, ⟨389, true, (168077/500000)⟩, ⟨139, true, (375913/1000000)⟩, ⟨137, true, (333757/1000000)⟩, ⟨136, false, (142793/500000)⟩, ⟨259, true, (384221/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [28, 97, 96], ⟨689, true, (59523/200000)⟩⟩, ⟨.polynomial 110, [28, 67], ⟨67, true, (398/3125)⟩⟩, ⟨.polynomial 62, [45, 76], ⟨59, true, (21331/125000)⟩⟩, ⟨.polynomial 64, [12], ⟨123, true, (193767/500000)⟩⟩, ⟨.polynomial 65, [59], ⟨145, false, (66239/250000)⟩⟩, ⟨.polynomial 66, [59], ⟨345, false, (144683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 39, 76, 47, 121, 10, 105], ⟨169, true, (40721/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [99, 26, 23, 124, 70, 118, 30], ⟨267, true, (55749/500000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (55749/500000)⟩, ⟨169, true, (40721/200000)⟩, ⟨345, false, (144683/500000)⟩, ⟨145, false, (66239/250000)⟩, ⟨123, true, (193767/500000)⟩, ⟨59, true, (21331/125000)⟩, ⟨67, true, (398/3125)⟩, ⟨689, true, (59523/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨267, true, (55749/500000)⟩, ⟨169, true, (40721/200000)⟩, ⟨345, false, (144683/500000)⟩, ⟨145, false, (66239/250000)⟩, ⟨123, true, (193767/500000)⟩, ⟨59, true, (21331/125000)⟩, ⟨67, true, (398/3125)⟩, ⟨689, true, (59523/200000)⟩, ⟨156, true, (379379/1000000)⟩, ⟨469, true, (339301/1000000)⟩, ⟨146, true, (375951/1000000)⟩, ⟨389, true, (168077/500000)⟩, ⟨137, true, (333757/1000000)⟩, ⟨136, false, (142793/500000)⟩, ⟨259, true, (384221/1000000)⟩, ⟨237, true, (32573/100000)⟩, ⟨78, false, (534729/1000000)⟩, ⟨78, true, (330781/1000000)⟩, ⟨18, true, (172779/500000)⟩, ⟨48, true, (434169/1000000)⟩, ⟨37, true, (168101/500000)⟩, ⟨25, true, (14983/40000)⟩, ⟨79, true, (124383/500000)⟩, ⟨578, true, (118019/500000)⟩, ⟨347, true, (120881/500000)⟩, ⟨46, true, (93839/500000)⟩, ⟨568, true, (4008/15625)⟩, ⟨269, true, (45941/200000)⟩, ⟨247, true, (19569/100000)⟩, ⟨256, true, (31121/200000)⟩, ⟨27, true, (7543/40000)⟩, ⟨678, true, (22323/200000)⟩, ⟨167, true, (147757/1000000)⟩, ⟨356, true, (170169/1000000)⟩, ⟨489, true, (20497/125000)⟩, ⟨38, true, (60457/500000)⟩, ⟨157, true, (60419/500000)⟩, ⟨13, true, (207327/1000000)⟩, ⟨589, true, (7681/40000)⟩, ⟨346, true, (21427/125000)⟩, ⟨28, true, (119081/1000000)⟩, ⟨569, true, (325443/1000000)⟩, ⟨14, true, (337153/1000000)⟩, ⟨45, true, (59747/200000)⟩, ⟨135, true, (355317/500000)⟩, ⟨134, true, (183761/250000)⟩, ⟨289, true, (701413/1000000)⟩, ⟨89, true, (11344/15625)⟩, ⟨58, true, (178713/250000)⟩, ⟨35, true, (355317/500000)⟩, ⟨156, false, (121297/200000)⟩, ⟨127, true, (4969/20000)⟩, ⟨567, true, (1731/15625)⟩, ⟨56, true, (171333/500000)⟩, ⟨56, false, (486581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 35, 36, 39, 41, 43, 44, 45, 46, 47, 48, 50, 51, 59, 60, 62, 63, 64, 65, 66, 67, 70, 72, 76, 78, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [54, 52, 6, 89, 49, 33], ⟨357, true, (2429/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [55, 53, 7, 90, 38, 56, 14], ⟨137, false, (64599/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [68, 28, 89, 55, 7, 49], ⟨69, true, (301943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [69, 29, 90, 56, 68, 41], ⟨689, false, (210227/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [20, 35, 91, 10, 96, 19, 90], ⟨236, true, (33369/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [70, 12, 2, 92, 71, 10], ⟨56, false, (467773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [71, 13, 3, 93, 71], ⟨69, false, (12147/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,5, false⟩, [72, 14, 4, 94, 28, 66, 21], ⟨256, false, (286783/1000000)⟩⟩]
def state23 : List Endpoint := [⟨256, false, (286783/1000000)⟩, ⟨69, false, (12147/25000)⟩, ⟨56, false, (467773/1000000)⟩, ⟨236, true, (33369/250000)⟩, ⟨689, false, (210227/500000)⟩, ⟨69, true, (301943/1000000)⟩, ⟨137, false, (64599/125000)⟩, ⟨357, true, (2429/12500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [73, 15, 5, 95, 48, 54], ⟨268, true, (114857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [74, 16, 6, 96, 52, 84, 83], ⟨456, true, (162857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [75, 17, 7, 97, 29, 44], ⟨468, true, (164821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [76, 18, 8, 98, 59, 49], ⟨568, true, (263103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 81, 34, 29, 55, 87, 86], ⟨457, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 52, 97, 8, 34, 62, 56], ⟨56, true, (376473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 53, 98, 9, 44, 34, 104], ⟨67, true, (152093/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [76, 4, 6, 99, 106, 57, 33], ⟨16, true, (171077/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (171077/1000000)⟩, ⟨67, true, (152093/1000000)⟩, ⟨56, true, (376473/1000000)⟩, ⟨457, true, (114829/1000000)⟩, ⟨568, true, (263103/1000000)⟩, ⟨468, true, (164821/1000000)⟩, ⟨456, true, (162857/1000000)⟩, ⟨268, true, (114857/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [77, 5, 7, 100, 99, 3, 39], ⟨567, true, (58477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [77, 53, 68, 100, 101, 7, 27], ⟨467, true, (146507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [74, 28, 99, 57, 20, 21], ⟨456, false, (25389/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [75, 92, 31, 43, 23, 104], ⟨127, true, (261349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [76, 93, 32, 44, 64, 96], ⟨157, true, (12243/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [76, 29, 102, 54, 113, 42, 112], ⟨26, true, (30719/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [77, 30, 103, 55, 78, 98], ⟨146, false, (600221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [78, 2, 35, 22, 115, 44, 114], ⟨27, true, (200219/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (200219/1000000)⟩, ⟨146, false, (600221/1000000)⟩, ⟨26, true, (30719/250000)⟩, ⟨157, true, (12243/100000)⟩, ⟨127, true, (261349/1000000)⟩, ⟨456, false, (25389/100000)⟩, ⟨467, true, (146507/1000000)⟩, ⟨567, true, (58477/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨27, true, (200219/1000000)⟩, ⟨146, false, (600221/1000000)⟩, ⟨26, true, (30719/250000)⟩, ⟨157, true, (12243/100000)⟩, ⟨127, true, (261349/1000000)⟩, ⟨456, false, (25389/100000)⟩, ⟨467, true, (146507/1000000)⟩, ⟨567, true, (58477/500000)⟩, ⟨16, true, (171077/1000000)⟩, ⟨67, true, (152093/1000000)⟩, ⟨56, true, (376473/1000000)⟩, ⟨457, true, (114829/1000000)⟩, ⟨568, true, (263103/1000000)⟩, ⟨468, true, (164821/1000000)⟩, ⟨456, true, (162857/1000000)⟩, ⟨256, false, (286783/1000000)⟩, ⟨69, false, (12147/25000)⟩, ⟨56, false, (467773/1000000)⟩, ⟨236, true, (33369/250000)⟩, ⟨689, false, (210227/500000)⟩, ⟨137, false, (64599/125000)⟩, ⟨267, true, (55749/500000)⟩, ⟨169, true, (40721/200000)⟩, ⟨123, true, (193767/500000)⟩, ⟨689, true, (59523/200000)⟩, ⟨469, true, (339301/1000000)⟩, ⟨389, true, (168077/500000)⟩, ⟨137, true, (333757/1000000)⟩, ⟨18, true, (172779/500000)⟩, ⟨79, true, (124383/500000)⟩, ⟨347, true, (120881/500000)⟩, ⟨46, true, (93839/500000)⟩, ⟨269, true, (45941/200000)⟩, ⟨247, true, (19569/100000)⟩, ⟨256, true, (31121/200000)⟩, ⟨678, true, (22323/200000)⟩, ⟨167, true, (147757/1000000)⟩, ⟨356, true, (170169/1000000)⟩, ⟨489, true, (20497/125000)⟩, ⟨38, true, (60457/500000)⟩, ⟨569, true, (325443/1000000)⟩, ⟨134, true, (183761/250000)⟩, ⟨289, true, (701413/1000000)⟩, ⟨156, false, (121297/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 28, 31, 33, 35, 36, 42, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 65, 69, 70, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [20, 36, 68, 69, 41, 30], ⟨346, true, (87891/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 37, 7, 63, 64, 62, 41], ⟨579, true, (25803/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [45, 38, 9, 5, 72, 43, 1], ⟨347, true, (251987/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [22, 61, 62, 38, 11, 31, 79], ⟨17, true, (41533/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [23, 62, 63, 39, 79, 20], ⟨67, false, (250367/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [24, 63, 64, 40, 37, 47], ⟨279, true, (205953/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,9, false⟩, [25, 64, 65, 41, 31, 44], ⟨479, true, (111319/1000000)⟩⟩, ⟨.polynomial 67, [75, 14], ⟨35, true, (179201/250000)⟩⟩]
def state26 : List Endpoint := [⟨35, true, (179201/250000)⟩, ⟨479, true, (111319/1000000)⟩, ⟨279, true, (205953/1000000)⟩, ⟨67, false, (250367/1000000)⟩, ⟨17, true, (41533/250000)⟩, ⟨347, true, (251987/1000000)⟩, ⟨579, true, (25803/200000)⟩, ⟨346, true, (87891/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [15, 43], ⟨58, true, (735419/1000000)⟩⟩, ⟨.polynomial 69, [18, 68], ⟨89, true, (751943/1000000)⟩⟩, ⟨.polynomial 70, [31, 69], ⟨289, true, (177837/250000)⟩⟩, ⟨.polynomial 71, [79, 17], ⟨134, true, (746357/1000000)⟩⟩, ⟨.polynomial 72, [80, 19], ⟨135, true, (179201/250000)⟩⟩, ⟨.polynomial 73, [13, 90, 84], ⟨25, true, (386219/1000000)⟩⟩, ⟨.polynomial 74, [92, 91, 25], ⟨45, true, (300829/1000000)⟩⟩, ⟨.polynomial 75, [93, 11, 77], ⟨14, true, (88033/250000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (88033/250000)⟩, ⟨45, true, (300829/1000000)⟩, ⟨25, true, (386219/1000000)⟩, ⟨135, true, (179201/250000)⟩, ⟨134, true, (746357/1000000)⟩, ⟨289, true, (177837/250000)⟩, ⟨89, true, (751943/1000000)⟩, ⟨58, true, (735419/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 76, [47, 91, 29], ⟨48, true, (445499/1000000)⟩⟩, ⟨.polynomial 111, [34, 26, 24], ⟨57, false, (99363/500000)⟩⟩, ⟨.polynomial 77, [73, 28, 93], ⟨568, false, (203511/500000)⟩⟩, ⟨.polynomial 79, [37, 53, 56], ⟨235, true, (1837/4000)⟩⟩, ⟨.polynomial 80, [38, 52, 86], ⟨239, true, (456181/1000000)⟩⟩, ⟨.polynomial 81, [54, 15, 14], ⟨249, true, (256481/500000)⟩⟩, ⟨.polynomial 86, [91, 88, 44], ⟨139, true, (77921/200000)⟩⟩, ⟨.polynomial 112, [29, 16, 82], ⟨469, true, (175413/500000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (175413/500000)⟩, ⟨139, true, (77921/200000)⟩, ⟨249, true, (256481/500000)⟩, ⟨239, true, (456181/1000000)⟩, ⟨235, true, (1837/4000)⟩, ⟨568, false, (203511/500000)⟩, ⟨57, false, (99363/500000)⟩, ⟨48, true, (445499/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 113, [27, 31, 60], ⟨156, true, (387141/1000000)⟩⟩, ⟨.polynomial 88, [32, 23, 84], ⟨569, true, (338969/1000000)⟩⟩, ⟨.polynomial 2, [106, 17, 12, 65, 83], ⟨28, true, (13131/100000)⟩⟩, ⟨.polynomial 4, [19, 102, 66, 37, 82], ⟨36, true, (127991/1000000)⟩⟩, ⟨.polynomial 89, [16, 96, 25, 97, 48], ⟨346, true, (89829/500000)⟩⟩, ⟨.polynomial 114, [15, 43, 14, 63, 46], ⟨245, true, (117267/500000)⟩⟩, ⟨.polynomial 92, [94, 4, 93, 42, 35], ⟨589, true, (220539/1000000)⟩⟩, ⟨.polynomial 93, [110, 19, 15, 54, 82], ⟨13, true, (234883/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (234883/1000000)⟩, ⟨589, true, (220539/1000000)⟩, ⟨245, true, (117267/500000)⟩, ⟨346, true, (89829/500000)⟩, ⟨36, true, (127991/1000000)⟩, ⟨28, true, (13131/100000)⟩, ⟨569, true, (338969/1000000)⟩, ⟨156, true, (387141/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 115, [34, 46, 42, 104, 47], ⟨46, true, (191863/1000000)⟩⟩, ⟨.polynomial 116, [5, 40, 43, 101, 28], ⟨356, true, (199631/1000000)⟩⟩, ⟨.polynomial 117, [1, 58, 109, 10, 50], ⟨468, true, (184671/1000000)⟩⟩, ⟨.polynomial 118, [45, 95, 110, 10, 16], ⟨16, true, (174477/1000000)⟩⟩, ⟨.polynomial 119, [46, 60, 111, 10, 17], ⟨69, true, (44091/125000)⟩⟩, ⟨.polynomial 119, [47, 61, 112, 11, 53], ⟨568, true, (7387/25000)⟩⟩, ⟨.polynomial 120, [115, 74, 34, 45, 33], ⟨157, true, (13249/100000)⟩⟩, ⟨.polynomial 121, [116, 98, 68, 46, 34], ⟨579, true, (150751/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (150751/1000000)⟩, ⟨157, true, (13249/100000)⟩, ⟨568, true, (7387/25000)⟩, ⟨69, true, (44091/125000)⟩, ⟨16, true, (174477/1000000)⟩, ⟨468, true, (184671/1000000)⟩, ⟨356, true, (199631/1000000)⟩, ⟨46, true, (191863/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨579, true, (150751/1000000)⟩, ⟨157, true, (13249/100000)⟩, ⟨568, true, (7387/25000)⟩, ⟨69, true, (44091/125000)⟩, ⟨16, true, (174477/1000000)⟩, ⟨468, true, (184671/1000000)⟩, ⟨356, true, (199631/1000000)⟩, ⟨13, true, (234883/1000000)⟩, ⟨589, true, (220539/1000000)⟩, ⟨245, true, (117267/500000)⟩, ⟨346, true, (89829/500000)⟩, ⟨28, true, (13131/100000)⟩, ⟨569, true, (338969/1000000)⟩, ⟨139, true, (77921/200000)⟩, ⟨249, true, (256481/500000)⟩, ⟨239, true, (456181/1000000)⟩, ⟨235, true, (1837/4000)⟩, ⟨568, false, (203511/500000)⟩, ⟨57, false, (99363/500000)⟩, ⟨48, true, (445499/1000000)⟩, ⟨14, true, (88033/250000)⟩, ⟨45, true, (300829/1000000)⟩, ⟨25, true, (386219/1000000)⟩, ⟨135, true, (179201/250000)⟩, ⟨134, true, (746357/1000000)⟩, ⟨289, true, (177837/250000)⟩, ⟨89, true, (751943/1000000)⟩, ⟨58, true, (735419/1000000)⟩, ⟨35, true, (179201/250000)⟩, ⟨67, false, (250367/1000000)⟩, ⟨26, true, (30719/250000)⟩, ⟨127, true, (261349/1000000)⟩, ⟨467, true, (146507/1000000)⟩, ⟨567, true, (58477/500000)⟩, ⟨67, true, (152093/1000000)⟩, ⟨56, true, (376473/1000000)⟩, ⟨457, true, (114829/1000000)⟩, ⟨456, true, (162857/1000000)⟩, ⟨69, false, (12147/25000)⟩, ⟨56, false, (467773/1000000)⟩, ⟨236, true, (33369/250000)⟩, ⟨689, false, (210227/500000)⟩, ⟨123, true, (193767/500000)⟩, ⟨689, true, (59523/200000)⟩, ⟨389, true, (168077/500000)⟩, ⟨137, true, (333757/1000000)⟩, ⟨79, true, (124383/500000)⟩, ⟨247, true, (19569/100000)⟩, ⟨256, true, (31121/200000)⟩, ⟨156, false, (121297/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 42, 44, 46, 47, 49, 50, 51, 54, 56, 57, 58, 59, 63, 64, 66, 67, 69, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [11, 44, 26, 80, 52], ⟨38, true, (4067/31250)⟩⟩, ⟨.polynomial 94, [20, 9, 27, 71, 62], ⟨489, true, (95939/500000)⟩⟩, ⟨.polynomial 122, [82, 5, 46, 32, 17, 83, 54], ⟨36, true, (66477/500000)⟩⟩, ⟨.polynomial 28, [78, 50, 77, 82, 48, 81, 62], ⟨167, true, (78051/500000)⟩⟩, ⟨.polynomial 29, [79, 18, 76, 83, 17, 82, 63], ⟨169, true, (208679/1000000)⟩⟩, ⟨.polynomial 123, [70, 27, 51, 53, 8, 82, 34], ⟨259, true, (85819/200000)⟩⟩, ⟨.polynomial 30, [87, 0, 49, 28, 32, 54, 44], ⟨258, true, (559513/1000000)⟩⟩, ⟨.polynomial 31, [71, 23, 51, 84, 78, 0, 60], ⟨378, true, (167343/1000000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (167343/1000000)⟩, ⟨258, true, (559513/1000000)⟩, ⟨259, true, (85819/200000)⟩, ⟨169, true, (208679/1000000)⟩, ⟨167, true, (78051/500000)⟩, ⟨36, true, (66477/500000)⟩, ⟨489, true, (95939/500000)⟩, ⟨38, true, (4067/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [72, 56, 51, 85, 73, 1, 61], ⟨678, true, (3127/25000)⟩⟩, ⟨.polynomial 98, [31, 54, 86, 16, 92, 51, 59], ⟨27, true, (53277/250000)⟩⟩, ⟨.polynomial 99, [19, 85, 47, 52, 88, 33, 61], ⟨256, true, (172947/1000000)⟩⟩, ⟨.polynomial 100, [20, 56, 47, 53, 88, 35, 61], ⟨247, true, (219269/1000000)⟩⟩, ⟨.polynomial 101, [1, 57, 45, 54, 89, 87, 62], ⟨267, true, (127433/1000000)⟩⟩, ⟨.polynomial 102, [2, 26, 25, 55, 7, 88, 63], ⟨269, true, (68069/250000)⟩⟩, ⟨.polynomial 37, [100, 51, 42, 92, 36, 24, 72], ⟨46, true, (100397/500000)⟩⟩, ⟨.polynomial 106, [39, 48, 83, 21, 60, 52, 64], ⟨347, true, (264161/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (264161/1000000)⟩, ⟨46, true, (100397/500000)⟩, ⟨269, true, (68069/250000)⟩, ⟨267, true, (127433/1000000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨256, true, (172947/1000000)⟩, ⟨27, true, (53277/250000)⟩, ⟨678, true, (3127/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [97, 16, 59, 99, 42, 49, 54], ⟨578, true, (4169/15625)⟩⟩, ⟨.polynomial 124, [103, 19, 33, 98, 39, 90, 80], ⟨268, true, (121059/1000000)⟩⟩, ⟨.polynomial 125, [39, 82, 88, 64, 37, 18, 79], ⟨479, true, (134937/1000000)⟩⟩, ⟨.polynomial 42, [54, 83, 100, 19, 46, 84, 36], ⟨79, true, (288499/1000000)⟩⟩, ⟨.polynomial 126, [9, 84, 2, 20, 13, 85, 37], ⟨279, true, (53049/250000)⟩⟩, ⟨.polynomial 43, [11, 104, 98], ⟨25, true, (99777/250000)⟩⟩, ⟨.polynomial 46, [7, 103, 27], ⟨48, true, (95693/200000)⟩⟩, ⟨.polynomial 127, [107, 3, 4], ⟨49, true, (129109/250000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (129109/250000)⟩, ⟨48, true, (95693/200000)⟩, ⟨25, true, (99777/250000)⟩, ⟨279, true, (53049/250000)⟩, ⟨79, true, (288499/1000000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨268, true, (121059/1000000)⟩, ⟨578, true, (4169/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨49, true, (129109/250000)⟩, ⟨48, true, (95693/200000)⟩, ⟨25, true, (99777/250000)⟩, ⟨279, true, (53049/250000)⟩, ⟨79, true, (288499/1000000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨268, true, (121059/1000000)⟩, ⟨578, true, (4169/15625)⟩, ⟨347, true, (264161/1000000)⟩, ⟨269, true, (68069/250000)⟩, ⟨267, true, (127433/1000000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨256, true, (172947/1000000)⟩, ⟨27, true, (53277/250000)⟩, ⟨678, true, (3127/25000)⟩, ⟨378, true, (167343/1000000)⟩, ⟨169, true, (208679/1000000)⟩, ⟨167, true, (78051/500000)⟩, ⟨36, true, (66477/500000)⟩, ⟨489, true, (95939/500000)⟩, ⟨38, true, (4067/31250)⟩, ⟨579, true, (150751/1000000)⟩, ⟨157, true, (13249/100000)⟩, ⟨568, true, (7387/25000)⟩, ⟨69, true, (44091/125000)⟩, ⟨16, true, (174477/1000000)⟩, ⟨356, true, (199631/1000000)⟩, ⟨13, true, (234883/1000000)⟩, ⟨346, true, (89829/500000)⟩, ⟨28, true, (13131/100000)⟩, ⟨57, false, (99363/500000)⟩, ⟨14, true, (88033/250000)⟩, ⟨45, true, (300829/1000000)⟩, ⟨134, true, (746357/1000000)⟩, ⟨289, true, (177837/250000)⟩, ⟨127, true, (261349/1000000)⟩, ⟨467, true, (146507/1000000)⟩, ⟨567, true, (58477/500000)⟩, ⟨67, true, (152093/1000000)⟩, ⟨56, true, (376473/1000000)⟩, ⟨56, false, (467773/1000000)⟩, ⟨236, true, (33369/250000)⟩, ⟨689, false, (210227/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25840398201/31500500000)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 34, 35, 42, 44, 45, 48, 49, 55, 56, 57, 58, 59, 63, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [39, 72, 23], ⟨58, true, (764953/1000000)⟩⟩, ⟨.polynomial 128, [31, 5, 22], ⟨59, true, (60131/250000)⟩⟩, ⟨.polynomial 49, [27, 74, 60], ⟨18, true, (360477/1000000)⟩⟩, ⟨.polynomial 50, [41, 75, 17], ⟨78, true, (370173/1000000)⟩⟩, ⟨.polynomial 51, [8, 56, 60], ⟨78, false, (123749/250000)⟩⟩, ⟨.polynomial 52, [46, 75, 33], ⟨234, true, (203067/500000)⟩⟩, ⟨.polynomial 107, [47, 16, 72], ⟨237, true, (353909/1000000)⟩⟩, ⟨.polynomial 108, [76, 10, 28], ⟨259, true, (455947/1000000)⟩⟩]
def state34 : List Endpoint := [⟨259, true, (455947/1000000)⟩, ⟨237, true, (353909/1000000)⟩, ⟨234, true, (203067/500000)⟩, ⟨78, false, (123749/250000)⟩, ⟨78, true, (370173/1000000)⟩, ⟨18, true, (360477/1000000)⟩, ⟨59, true, (60131/250000)⟩, ⟨58, true, (764953/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [18, 14, 22], ⟨278, true, (93393/250000)⟩⟩, ⟨.polynomial 129, [0, 54, 65], ⟨279, false, (409923/1000000)⟩⟩, ⟨.polynomial 130, [53, 36, 77], ⟨156, false, (72983/125000)⟩⟩, ⟨.polynomial 56, [78, 77, 28], ⟨137, true, (171051/500000)⟩⟩, ⟨.polynomial 57, [79, 76, 28], ⟨139, true, (394679/1000000)⟩⟩, ⟨.polynomial 58, [28, 76, 69], ⟨389, true, (353343/1000000)⟩⟩, ⟨.polynomial 59, [74, 50, 31], ⟨146, true, (395609/1000000)⟩⟩, ⟨.polynomial 109, [51, 20, 72], ⟨469, true, (93611/250000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (93611/250000)⟩, ⟨146, true, (395609/1000000)⟩, ⟨389, true, (353343/1000000)⟩, ⟨139, true, (394679/1000000)⟩, ⟨137, true, (171051/500000)⟩, ⟨156, false, (72983/125000)⟩, ⟨279, false, (409923/1000000)⟩, ⟨278, true, (93393/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [38, 53, 33], ⟨156, true, (202773/500000)⟩⟩, ⟨.polynomial 131, [54, 38, 74], ⟨569, true, (72141/200000)⟩⟩, ⟨.polynomial 132, [41, 0, 60], ⟨589, true, (235731/1000000)⟩⟩, ⟨.polynomial 61, [33, 76, 75], ⟨689, true, (7777/25000)⟩⟩, ⟨.polynomial 133, [33, 10], ⟨29, true, (63857/500000)⟩⟩, ⟨.polynomial 64, [15], ⟨123, true, (203067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [77, 48, 61, 40, 49, 65], ⟨136, false, (246893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 49, 62, 41, 96, 10, 82], ⟨169, true, (222577/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (222577/1000000)⟩, ⟨136, false, (246893/1000000)⟩, ⟨123, true, (203067/500000)⟩, ⟨29, true, (63857/500000)⟩, ⟨689, true, (7777/25000)⟩, ⟨589, true, (235731/1000000)⟩, ⟨569, true, (72141/200000)⟩, ⟨156, true, (202773/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [64, 61, 62, 98, 51, 67, 1], ⟨137, false, (473451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [78, 48, 97, 64, 77, 6], ⟨689, false, (382009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,4, false⟩, [78, 6, 50, 98, 80, 26], ⟨46, false, (351051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [79, 7, 51, 99, 80, 25], ⟨56, false, (223447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [80, 8, 52, 100, 80], ⟨69, false, (94483/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,5, false⟩, [81, 9, 53, 101, 31, 76, 21], ⟨256, false, (252109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [82, 10, 54, 102, 59, 64], ⟨268, true, (122081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [83, 11, 55, 103, 10, 76], ⟨269, false, (427087/1000000)⟩⟩]
def state37 : List Endpoint := [⟨269, false, (427087/1000000)⟩, ⟨268, true, (122081/1000000)⟩, ⟨256, false, (252109/1000000)⟩, ⟨69, false, (94483/200000)⟩, ⟨56, false, (223447/500000)⟩, ⟨46, false, (351051/1000000)⟩, ⟨689, false, (382009/1000000)⟩, ⟨137, false, (473451/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨269, false, (427087/1000000)⟩, ⟨268, true, (122081/1000000)⟩, ⟨256, false, (252109/1000000)⟩, ⟨69, false, (94483/200000)⟩, ⟨56, false, (223447/500000)⟩, ⟨46, false, (351051/1000000)⟩, ⟨689, false, (382009/1000000)⟩, ⟨137, false, (473451/1000000)⟩, ⟨169, true, (222577/1000000)⟩, ⟨123, true, (203067/500000)⟩, ⟨689, true, (7777/25000)⟩, ⟨589, true, (235731/1000000)⟩, ⟨156, true, (202773/500000)⟩, ⟨469, true, (93611/250000)⟩, ⟨146, true, (395609/1000000)⟩, ⟨389, true, (353343/1000000)⟩, ⟨137, true, (171051/500000)⟩, ⟨156, false, (72983/125000)⟩, ⟨237, true, (353909/1000000)⟩, ⟨78, false, (123749/250000)⟩, ⟨78, true, (370173/1000000)⟩, ⟨18, true, (360477/1000000)⟩, ⟨59, true, (60131/250000)⟩, ⟨58, true, (764953/1000000)⟩, ⟨48, true, (95693/200000)⟩, ⟨25, true, (99777/250000)⟩, ⟨79, true, (288499/1000000)⟩, ⟨578, true, (4169/15625)⟩, ⟨347, true, (264161/1000000)⟩, ⟨269, true, (68069/250000)⟩, ⟨267, true, (127433/1000000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨256, true, (172947/1000000)⟩, ⟨27, true, (53277/250000)⟩, ⟨678, true, (3127/25000)⟩, ⟨167, true, (78051/500000)⟩, ⟨36, true, (66477/500000)⟩, ⟨489, true, (95939/500000)⟩, ⟨38, true, (4067/31250)⟩, ⟨157, true, (13249/100000)⟩, ⟨69, true, (44091/125000)⟩, ⟨356, true, (199631/1000000)⟩, ⟨14, true, (88033/250000)⟩, ⟨45, true, (300829/1000000)⟩, ⟨134, true, (746357/1000000)⟩, ⟨127, true, (261349/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25709054921/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289179/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 20, 21, 25, 27, 28, 29, 30, 31, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 54, 56, 58, 63, 64, 65, 67, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 10, 40, 72, 43, 62, 61], ⟨456, true, (166761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [55, 11, 41, 73, 25, 38], ⟨468, true, (190173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [56, 12, 42, 74, 25, 13], ⟨568, true, (37063/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [57, 60, 29, 23, 46, 65, 64], ⟨457, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [55, 2, 5, 74, 29, 47, 27], ⟨56, true, (394547/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [56, 3, 6, 75, 81, 47, 26], ⟨16, true, (178623/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [57, 4, 7, 76, 39, 81, 26], ⟨67, true, (33333/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 5, 8, 77, 76, 3, 34], ⟨567, true, (121571/1000000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (121571/1000000)⟩, ⟨67, true, (33333/200000)⟩, ⟨16, true, (178623/1000000)⟩, ⟨56, true, (394547/1000000)⟩, ⟨457, true, (115051/1000000)⟩, ⟨568, true, (37063/125000)⟩, ⟨468, true, (190173/1000000)⟩, ⟨456, true, (166761/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 47, 53, 77, 78, 7, 22], ⟨467, true, (75551/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [57, 19, 38, 10, 57], ⟨268, false, (293139/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [57, 70, 26, 38, 19, 81], ⟨127, true, (26883/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [57, 23, 78, 52, 88, 36, 87], ⟨26, true, (125479/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [19, 47, 78, 79, 21, 30], ⟨236, true, (29859/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [20, 48, 79, 80, 57, 41], ⟨346, true, (6203/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [31, 49, 6, 53, 82, 58, 0], ⟨347, true, (270211/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [21, 72, 73, 49, 9, 36, 88], ⟨17, true, (89481/500000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (89481/500000)⟩, ⟨347, true, (270211/1000000)⟩, ⟨346, true, (6203/31250)⟩, ⟨236, true, (29859/200000)⟩, ⟨26, true, (125479/1000000)⟩, ⟨127, true, (26883/100000)⟩, ⟨268, false, (293139/1000000)⟩, ⟨467, true, (75551/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [22, 73, 74, 50, 88, 19], ⟨67, false, (54939/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [23, 74, 75, 51, 7, 65], ⟨278, false, (104219/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,9, false⟩, [24, 75, 76, 52, 31, 55], ⟨479, true, (13787/100000)⟩⟩, ⟨.polynomial 69, [12, 77], ⟨89, true, (153303/200000)⟩⟩, ⟨.polynomial 71, [86, 11], ⟨134, true, (93869/125000)⟩⟩, ⟨.polynomial 72, [87, 13], ⟨135, true, (721421/1000000)⟩⟩, ⟨.polynomial 134, [58, 17, 63], ⟨35, true, (181783/250000)⟩⟩, ⟨.polynomial 135, [59, 16, 89], ⟨37, true, (392619/1000000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (392619/1000000)⟩, ⟨35, true, (181783/250000)⟩, ⟨135, true, (721421/1000000)⟩, ⟨134, true, (93869/125000)⟩, ⟨89, true, (153303/200000)⟩, ⟨479, true, (13787/100000)⟩, ⟨278, false, (104219/200000)⟩, ⟨67, false, (54939/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (392619/1000000)⟩, ⟨35, true, (181783/250000)⟩, ⟨135, true, (721421/1000000)⟩, ⟨134, true, (93869/125000)⟩, ⟨89, true, (153303/200000)⟩, ⟨479, true, (13787/100000)⟩, ⟨278, false, (104219/200000)⟩, ⟨67, false, (54939/250000)⟩, ⟨17, true, (89481/500000)⟩, ⟨347, true, (270211/1000000)⟩, ⟨236, true, (29859/200000)⟩, ⟨26, true, (125479/1000000)⟩, ⟨127, true, (26883/100000)⟩, ⟨467, true, (75551/500000)⟩, ⟨567, true, (121571/1000000)⟩, ⟨67, true, (33333/200000)⟩, ⟨56, true, (394547/1000000)⟩, ⟨457, true, (115051/1000000)⟩, ⟨568, true, (37063/125000)⟩, ⟨456, true, (166761/1000000)⟩, ⟨269, false, (427087/1000000)⟩, ⟨256, false, (252109/1000000)⟩, ⟨69, false, (94483/200000)⟩, ⟨56, false, (223447/500000)⟩, ⟨46, false, (351051/1000000)⟩, ⟨137, false, (473451/1000000)⟩, ⟨169, true, (222577/1000000)⟩, ⟨123, true, (203067/500000)⟩, ⟨689, true, (7777/25000)⟩, ⟨389, true, (353343/1000000)⟩, ⟨137, true, (171051/500000)⟩, ⟨78, false, (123749/250000)⟩, ⟨59, true, (60131/250000)⟩, ⟨25, true, (99777/250000)⟩, ⟨79, true, (288499/1000000)⟩, ⟨269, true, (68069/250000)⟩, ⟨267, true, (127433/1000000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨256, true, (172947/1000000)⟩, ⟨27, true, (53277/250000)⟩, ⟨678, true, (3127/25000)⟩, ⟨167, true, (78051/500000)⟩, ⟨38, true, (4067/31250)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 39, 40, 43, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 62, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 98, 99, 100] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [67, 66, 17], ⟨45, true, (301051/1000000)⟩⟩, ⟨.polynomial 75, [68, 9, 57], ⟨14, true, (182481/500000)⟩⟩, ⟨.polynomial 111, [25, 17, 16], ⟨57, false, (79329/500000)⟩⟩, ⟨.polynomial 77, [19, 68, 21], ⟨58, true, (784051/1000000)⟩⟩, ⟨.polynomial 77, [55, 20, 69], ⟨568, false, (97237/250000)⟩⟩, ⟨.polynomial 136, [15, 41, 66], ⟨237, true, (5777/15625)⟩⟩, ⟨.polynomial 137, [43, 18, 62], ⟨124, true, (581099/1000000)⟩⟩, ⟨.polynomial 138, [13, 43, 47], ⟨268, false, (134291/500000)⟩⟩]
def state41 : List Endpoint := [⟨268, false, (134291/500000)⟩, ⟨124, true, (581099/1000000)⟩, ⟨237, true, (5777/15625)⟩, ⟨568, false, (97237/250000)⟩, ⟨58, true, (784051/1000000)⟩, ⟨57, false, (79329/500000)⟩, ⟨14, true, (182481/500000)⟩, ⟨45, true, (301051/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 86, [70, 67, 34], ⟨139, true, (408577/1000000)⟩⟩, ⟨.polynomial 112, [22, 14, 63], ⟨469, true, (95493/250000)⟩⟩, ⟨.polynomial 4, [11, 75, 52, 26, 61], ⟨36, true, (27147/200000)⟩⟩, ⟨.polynomial 6, [27, 15, 43, 76, 62], ⟨69, true, (370561/1000000)⟩⟩, ⟨.polynomial 139, [39, 73, 6, 74, 37], ⟨236, true, (76201/500000)⟩⟩, ⟨.polynomial 89, [16, 74, 22, 75, 38], ⟨346, true, (200587/1000000)⟩⟩, ⟨.polynomial 140, [13, 28, 80, 33, 37], ⟨457, true, (583/5000)⟩⟩, ⟨.polynomial 93, [83, 18, 13, 42, 63], ⟨13, true, (62197/250000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (62197/250000)⟩, ⟨457, true, (583/5000)⟩, ⟨346, true, (200587/1000000)⟩, ⟨236, true, (76201/500000)⟩, ⟨69, true, (370561/1000000)⟩, ⟨36, true, (27147/200000)⟩, ⟨469, true, (95493/250000)⟩, ⟨139, true, (408577/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 115, [27, 35, 32, 80, 37], ⟨46, true, (228543/1000000)⟩⟩, ⟨.polynomial 141, [41, 37, 5, 81, 7], ⟨26, false, (302293/1000000)⟩⟩, ⟨.polynomial 142, [29, 46, 83, 53, 40], ⟨268, true, (68113/500000)⟩⟩, ⟨.polynomial 116, [8, 33, 35, 80, 26], ⟨356, true, (12103/50000)⟩⟩, ⟨.polynomial 143, [36, 80, 85, 0, 15], ⟨36, true, (19027/125000)⟩⟩, ⟨.polynomial 117, [4, 49, 86, 11, 43], ⟨468, true, (28211/125000)⟩⟩, ⟨.polynomial 144, [38, 76, 10, 36, 29], ⟨569, true, (5812/15625)⟩⟩, ⟨.polynomial 119, [39, 51, 88, 0, 18], ⟨69, true, (202249/500000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (202249/500000)⟩, ⟨569, true, (5812/15625)⟩, ⟨468, true, (28211/125000)⟩, ⟨36, true, (19027/125000)⟩, ⟨356, true, (12103/50000)⟩, ⟨268, true, (68113/500000)⟩, ⟨26, false, (302293/1000000)⟩, ⟨46, true, (228543/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨69, true, (202249/500000)⟩, ⟨569, true, (5812/15625)⟩, ⟨468, true, (28211/125000)⟩, ⟨36, true, (19027/125000)⟩, ⟨356, true, (12103/50000)⟩, ⟨268, true, (68113/500000)⟩, ⟨26, false, (302293/1000000)⟩, ⟨46, true, (228543/1000000)⟩, ⟨13, true, (62197/250000)⟩, ⟨457, true, (583/5000)⟩, ⟨346, true, (200587/1000000)⟩, ⟨236, true, (76201/500000)⟩, ⟨139, true, (408577/1000000)⟩, ⟨268, false, (134291/500000)⟩, ⟨124, true, (581099/1000000)⟩, ⟨568, false, (97237/250000)⟩, ⟨58, true, (784051/1000000)⟩, ⟨57, false, (79329/500000)⟩, ⟨37, true, (392619/1000000)⟩, ⟨135, true, (721421/1000000)⟩, ⟨89, true, (153303/200000)⟩, ⟨67, false, (54939/250000)⟩, ⟨17, true, (89481/500000)⟩, ⟨567, true, (121571/1000000)⟩, ⟨67, true, (33333/200000)⟩, ⟨56, true, (394547/1000000)⟩, ⟨456, true, (166761/1000000)⟩, ⟨69, false, (94483/200000)⟩, ⟨56, false, (223447/500000)⟩, ⟨123, true, (203067/500000)⟩, ⟨689, true, (7777/25000)⟩, ⟨389, true, (353343/1000000)⟩, ⟨137, true, (171051/500000)⟩, ⟨78, false, (123749/250000)⟩, ⟨25, true, (99777/250000)⟩, ⟨79, true, (288499/1000000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨256, true, (172947/1000000)⟩, ⟨27, true, (53277/250000)⟩, ⟨167, true, (78051/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 19, 20, 21, 24, 26, 28, 31, 32, 38, 39, 40, 43, 46, 47, 51, 52, 53, 54, 55, 57, 58, 61, 62, 63, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 87, 88, 89, 90, 91] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 119, [25, 30, 58, 1, 27], ⟨568, true, (33303/100000)⟩⟩, ⟨.polynomial 119, [28, 16, 59, 2, 26], ⟨689, false, (189017/500000)⟩⟩, ⟨.polynomial 145, [20, 25, 61, 56, 23], ⟨357, true, (256557/1000000)⟩⟩, ⟨.polynomial 120, [62, 42, 25, 26, 24], ⟨157, true, (33013/200000)⟩⟩, ⟨.polynomial 121, [63, 54, 39, 27, 25], ⟨579, true, (198957/1000000)⟩⟩, ⟨.polynomial 146, [31, 43, 42, 65, 62, 64, 26], ⟨245, true, (34283/125000)⟩⟩, ⟨.polynomial 147, [29, 26, 56, 22, 1, 64, 39], ⟨569, true, (372943/1000000)⟩⟩, ⟨.polynomial 28, [62, 43, 61, 21, 39, 64, 52], ⟨167, true, (80493/500000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (80493/500000)⟩, ⟨569, true, (372943/1000000)⟩, ⟨245, true, (34283/125000)⟩, ⟨579, true, (198957/1000000)⟩, ⟨157, true, (33013/200000)⟩, ⟨357, true, (256557/1000000)⟩, ⟨689, false, (189017/500000)⟩, ⟨568, true, (33303/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 148, [11, 64, 62, 42, 26, 45, 29], ⟨235, true, (542307/1000000)⟩⟩, ⟨.polynomial 123, [59, 43, 44, 46, 9, 65, 30], ⟨259, true, (56713/100000)⟩⟩, ⟨.polynomial 30, [68, 0, 40, 44, 30, 47, 37], ⟨258, true, (163767/250000)⟩⟩, ⟨.polynomial 31, [60, 2, 42, 67, 64, 0, 54], ⟨378, true, (7661/40000)⟩⟩, ⟨.polynomial 32, [61, 49, 42, 68, 62, 1, 55], ⟨678, true, (140687/1000000)⟩⟩, ⟨.polynomial 98, [47, 45, 69, 21, 72, 42, 53], ⟨27, true, (14079/62500)⟩⟩, ⟨.polynomial 99, [8, 69, 40, 43, 71, 33, 55], ⟨256, true, (182917/1000000)⟩⟩, ⟨.polynomial 101, [0, 47, 38, 44, 71, 70, 55], ⟨267, true, (17199/125000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (17199/125000)⟩, ⟨256, true, (182917/1000000)⟩, ⟨27, true, (14079/62500)⟩, ⟨678, true, (140687/1000000)⟩, ⟨378, true, (7661/40000)⟩, ⟨258, true, (163767/250000)⟩, ⟨259, true, (56713/100000)⟩, ⟨235, true, (542307/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 102, [1, 28, 9, 45, 6, 71, 56], ⟨269, true, (318249/1000000)⟩⟩, ⟨.polynomial 149, [42, 5, 75, 14, 33, 71, 32], ⟨37, true, (221549/500000)⟩⟩, ⟨.polynomial 38, [76, 13, 48, 77, 38, 41, 45], ⟨578, true, (14883/50000)⟩⟩, ⟨.polynomial 42, [44, 68, 77, 14, 35, 69, 34], ⟨79, true, (164691/500000)⟩⟩, ⟨.polynomial 126, [5, 69, 25, 15, 9, 70, 35], ⟨279, true, (5401/20000)⟩⟩, ⟨.polynomial 150, [47, 70, 23, 16, 73, 71, 36], ⟨479, true, (35511/200000)⟩⟩, ⟨.polynomial 43, [8, 81, 78], ⟨25, true, (6426/15625)⟩⟩, ⟨.polynomial 151, [0, 70, 12], ⟨28, true, (189837/1000000)⟩⟩]
def state46 : List Endpoint := [⟨28, true, (189837/1000000)⟩, ⟨25, true, (6426/15625)⟩, ⟨479, true, (35511/200000)⟩, ⟨279, true, (5401/20000)⟩, ⟨79, true, (164691/500000)⟩, ⟨578, true, (14883/50000)⟩, ⟨37, true, (221549/500000)⟩, ⟨269, true, (318249/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨28, true, (189837/1000000)⟩, ⟨25, true, (6426/15625)⟩, ⟨479, true, (35511/200000)⟩, ⟨279, true, (5401/20000)⟩, ⟨79, true, (164691/500000)⟩, ⟨578, true, (14883/50000)⟩, ⟨37, true, (221549/500000)⟩, ⟨269, true, (318249/1000000)⟩, ⟨267, true, (17199/125000)⟩, ⟨256, true, (182917/1000000)⟩, ⟨27, true, (14079/62500)⟩, ⟨678, true, (140687/1000000)⟩, ⟨378, true, (7661/40000)⟩, ⟨167, true, (80493/500000)⟩, ⟨579, true, (198957/1000000)⟩, ⟨157, true, (33013/200000)⟩, ⟨357, true, (256557/1000000)⟩, ⟨689, false, (189017/500000)⟩, ⟨568, true, (33303/100000)⟩, ⟨468, true, (28211/125000)⟩, ⟨356, true, (12103/50000)⟩, ⟨268, true, (68113/500000)⟩, ⟨26, false, (302293/1000000)⟩, ⟨46, true, (228543/1000000)⟩, ⟨13, true, (62197/250000)⟩, ⟨457, true, (583/5000)⟩, ⟨346, true, (200587/1000000)⟩, ⟨236, true, (76201/500000)⟩, ⟨268, false, (134291/500000)⟩, ⟨57, false, (79329/500000)⟩, ⟨67, false, (54939/250000)⟩, ⟨567, true, (121571/1000000)⟩, ⟨67, true, (33333/200000)⟩, ⟨56, true, (394547/1000000)⟩, ⟨456, true, (166761/1000000)⟩, ⟨56, false, (223447/500000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 41, 45, 47, 48, 49, 50, 52, 64, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 152, [10, 30, 8], ⟨26, true, (1431/10000)⟩⟩, ⟨.polynomial 153, [23, 51, 29], ⟨28, false, (3823/8000)⟩⟩, ⟨.polynomial 154, [8, 53, 18], ⟨35, true, (158531/200000)⟩⟩, ⟨.polynomial 154, [44, 9, 54], ⟨357, false, (340397/1000000)⟩⟩, ⟨.polynomial 155, [56, 55, 29], ⟨45, true, (1513/5000)⟩⟩, ⟨.polynomial 46, [28, 55, 24], ⟨48, true, (547231/1000000)⟩⟩, ⟨.polynomial 127, [58, 10, 8], ⟨49, true, (599937/1000000)⟩⟩, ⟨.polynomial 156, [1, 0, 46], ⟨489, true, (270673/1000000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (270673/1000000)⟩, ⟨49, true, (599937/1000000)⟩, ⟨48, true, (547231/1000000)⟩, ⟨45, true, (1513/5000)⟩, ⟨357, false, (340397/1000000)⟩, ⟨35, true, (158531/200000)⟩, ⟨28, false, (3823/8000)⟩, ⟨26, true, (1431/10000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 48, [41, 58, 26], ⟨58, true, (820577/1000000)⟩⟩, ⟨.polynomial 128, [38, 13, 23], ⟨59, true, (369681/1000000)⟩⟩, ⟨.polynomial 50, [42, 60, 21], ⟨78, true, (12511/31250)⟩⟩, ⟨.polynomial 51, [0, 15, 53], ⟨89, true, (411367/500000)⟩⟩, ⟨.polynomial 52, [39, 61, 38], ⟨234, true, (445989/1000000)⟩⟩, ⟨.polynomial 53, [40, 22, 33], ⟨235, true, (577379/1000000)⟩⟩, ⟨.polynomial 55, [22, 35, 25], ⟨278, true, (82901/200000)⟩⟩, ⟨.polynomial 129, [0, 18, 57], ⟨289, true, (155511/200000)⟩⟩]
def state48 : List Endpoint := [⟨289, true, (155511/200000)⟩, ⟨278, true, (82901/200000)⟩, ⟨235, true, (577379/1000000)⟩, ⟨234, true, (445989/1000000)⟩, ⟨89, true, (411367/500000)⟩, ⟨78, true, (12511/31250)⟩, ⟨59, true, (369681/1000000)⟩, ⟨58, true, (820577/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 157, [12, 28, 21], ⟨358, true, (37197/250000)⟩⟩, ⟨.polynomial 58, [29, 62, 59], ⟨389, true, (15101/40000)⟩⟩, ⟨.polynomial 60, [33, 49, 31], ⟨156, true, (223811/500000)⟩⟩, ⟨.polynomial 131, [50, 33, 62], ⟨569, true, (51691/125000)⟩⟩, ⟨.polynomial 132, [38, 0, 37], ⟨589, true, (92131/250000)⟩⟩, ⟨.polynomial 61, [32, 64, 63], ⟨689, true, (326687/1000000)⟩⟩, ⟨.polynomial 158, [4, 39], ⟨368, true, (112939/1000000)⟩⟩, ⟨.polynomial 64, [10], ⟨123, true, (445989/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (445989/1000000)⟩, ⟨368, true, (112939/1000000)⟩, ⟨689, true, (326687/1000000)⟩, ⟨589, true, (92131/250000)⟩, ⟨569, true, (51691/125000)⟩, ⟨156, true, (223811/500000)⟩, ⟨389, true, (15101/40000)⟩, ⟨358, true, (37197/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [59, 55, 56, 75, 21, 44], ⟨357, true, (266003/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [60, 56, 57, 76, 20, 59], ⟨457, true, (117021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 44, 76, 59, 16, 14], ⟨69, true, (102393/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [67, 45, 77, 60, 66, 6], ⟨689, false, (69969/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [67, 6, 1, 78, 68, 18], ⟨56, false, (417583/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [68, 7, 2, 79, 68], ⟨69, false, (57101/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [69, 8, 3, 80, 30, 14], ⟨268, true, (76629/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [70, 9, 4, 81, 25, 23], ⟨468, true, (232683/1000000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (232683/1000000)⟩, ⟨268, true, (76629/500000)⟩, ⟨69, false, (57101/125000)⟩, ⟨56, false, (417583/1000000)⟩, ⟨689, false, (69969/200000)⟩, ⟨69, true, (102393/250000)⟩, ⟨457, true, (117021/1000000)⟩, ⟨357, true, (266003/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨468, true, (232683/1000000)⟩, ⟨268, true, (76629/500000)⟩, ⟨69, false, (57101/125000)⟩, ⟨56, false, (417583/1000000)⟩, ⟨689, false, (69969/200000)⟩, ⟨457, true, (117021/1000000)⟩, ⟨357, true, (266003/1000000)⟩, ⟨123, true, (445989/1000000)⟩, ⟨368, true, (112939/1000000)⟩, ⟨689, true, (326687/1000000)⟩, ⟨156, true, (223811/500000)⟩, ⟨358, true, (37197/250000)⟩, ⟨235, true, (577379/1000000)⟩, ⟨78, true, (12511/31250)⟩, ⟨58, true, (820577/1000000)⟩, ⟨45, true, (1513/5000)⟩, ⟨28, false, (3823/8000)⟩, ⟨26, true, (1431/10000)⟩, ⟨25, true, (6426/15625)⟩, ⟨79, true, (164691/500000)⟩, ⟨578, true, (14883/50000)⟩, ⟨37, true, (221549/500000)⟩, ⟨269, true, (318249/1000000)⟩, ⟨267, true, (17199/125000)⟩, ⟨256, true, (182917/1000000)⟩, ⟨27, true, (14079/62500)⟩, ⟨678, true, (140687/1000000)⟩, ⟨378, true, (7661/40000)⟩, ⟨356, true, (12103/50000)⟩, ⟨13, true, (62197/250000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 15, 18, 21, 23, 27, 30, 31, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 52, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [33, 36, 19, 13, 16, 31], ⟨278, false, (504817/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [33, 1, 2, 43, 19, 16, 15], ⟨56, true, (206949/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [34, 2, 3, 44, 27, 46, 15], ⟨67, true, (182939/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [35, 3, 4, 45, 44, 8, 23], ⟨567, true, (15927/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 30, 5, 27, 3], ⟨268, false, (113269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [36, 14, 27, 6, 36], ⟨269, false, (7931/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [36, 16, 46, 34, 18, 13], ⟨236, true, (18443/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [11, 43, 44, 33, 50, 9], ⟨67, false, (94609/500000)⟩⟩]
def state51 : List Endpoint := [⟨67, false, (94609/500000)⟩, ⟨236, true, (18443/100000)⟩, ⟨269, false, (7931/20000)⟩, ⟨268, false, (113269/500000)⟩, ⟨567, true, (15927/125000)⟩, ⟨67, true, (182939/1000000)⟩, ⟨56, true, (206949/500000)⟩, ⟨278, false, (504817/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,6, true⟩, [12, 44, 45, 34, 9, 2], ⟨267, false, (72489/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [13, 45, 46, 35, 4, 40], ⟨278, false, (94143/200000)⟩⟩, ⟨.polynomial 134, [45, 8, 38], ⟨36, false, (220537/1000000)⟩⟩, ⟨.polynomial 111, [14, 8, 7], ⟨57, false, (26807/250000)⟩⟩, ⟨.polynomial 77, [46, 10, 55], ⟨568, false, (369597/1000000)⟩⟩, ⟨.polynomial 159, [10, 56, 39], ⟨78, true, (208313/500000)⟩⟩, ⟨.polynomial 160, [0, 33, 50], ⟨89, true, (26219/31250)⟩⟩, ⟨.polynomial 136, [8, 38, 54], ⟨237, true, (207511/500000)⟩⟩]
def state52 : List Endpoint := [⟨237, true, (207511/500000)⟩, ⟨89, true, (26219/31250)⟩, ⟨78, true, (208313/500000)⟩, ⟨568, false, (369597/1000000)⟩, ⟨57, false, (26807/250000)⟩, ⟨36, false, (220537/1000000)⟩, ⟨278, false, (94143/200000)⟩, ⟨267, false, (72489/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 138, [6, 39, 42], ⟨268, false, (48109/250000)⟩⟩, ⟨.polynomial 161, [57, 25, 55], ⟨138, true, (298939/1000000)⟩⟩, ⟨.polynomial 162, [53, 10, 7, 6, 16], ⟨37, false, (228917/500000)⟩⟩, ⟨.polynomial 162, [40, 17, 8, 7, 11], ⟨35, true, (422131/500000)⟩⟩, ⟨.polynomial 162, [41, 18, 55, 12, 8], ⟨36, true, (163659/1000000)⟩⟩, ⟨.polynomial 163, [19, 40, 9, 23, 13], ⟨59, true, (3693/8000)⟩⟩, ⟨.polynomial 6, [20, 7, 0, 65, 24], ⟨58, true, (26693/31250)⟩⟩, ⟨.polynomial 164, [16, 64, 7, 47, 14], ⟨235, true, (128387/200000)⟩⟩]
def state53 : List Endpoint := [⟨235, true, (128387/200000)⟩, ⟨58, true, (26693/31250)⟩, ⟨59, true, (3693/8000)⟩, ⟨36, true, (163659/1000000)⟩, ⟨35, true, (422131/500000)⟩, ⟨37, false, (228917/500000)⟩, ⟨138, true, (298939/1000000)⟩, ⟨268, false, (48109/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨235, true, (128387/200000)⟩, ⟨58, true, (26693/31250)⟩, ⟨36, true, (163659/1000000)⟩, ⟨35, true, (422131/500000)⟩, ⟨37, false, (228917/500000)⟩, ⟨138, true, (298939/1000000)⟩, ⟨268, false, (48109/250000)⟩, ⟨568, false, (369597/1000000)⟩, ⟨67, false, (94609/500000)⟩, ⟨567, true, (15927/125000)⟩, ⟨56, true, (206949/500000)⟩, ⟨357, true, (266003/1000000)⟩, ⟨123, true, (445989/1000000)⟩, ⟨358, true, (37197/250000)⟩, ⟨26, true, (1431/10000)⟩, ⟨378, true, (7661/40000)⟩, ⟨13, true, (62197/250000)⟩, ⟨135, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 7, 11, 16, 20, 22, 30, 31, 35, 41, 51, 53, 54, 59, 63, 64, 67] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 165, [4, 17, 16, 11, 3], ⟨137, false, (6202/15625)⟩⟩, ⟨.polynomial 166, [4, 20, 3, 12, 5], ⟨356, true, (266581/1000000)⟩⟩, ⟨.polynomial 167, [2, 22, 14, 0, 19], ⟨236, true, (203757/1000000)⟩⟩, ⟨.polynomial 168, [23, 18, 8, 22, 2], ⟨368, true, (22983/200000)⟩⟩, ⟨.polynomial 169, [22, 11, 14, 17, 5], ⟨356, false, (153579/500000)⟩⟩, ⟨.polynomial 170, [19, 1, 26, 2, 11], ⟨36, true, (45981/250000)⟩⟩, ⟨.polynomial 116, [0, 15, 16, 25, 1], ⟨67, true, (100807/500000)⟩⟩]
def state54 : List Endpoint := [⟨67, true, (100807/500000)⟩, ⟨36, true, (45981/250000)⟩, ⟨356, false, (153579/500000)⟩, ⟨368, true, (22983/200000)⟩, ⟨236, true, (203757/1000000)⟩, ⟨356, true, (266581/1000000)⟩, ⟨137, false, (6202/15625)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 15) (low := (100807/500000)) (high := (94609/500000))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmpmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmmpmpp
