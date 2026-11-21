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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmppmmmp

/-! The scalar contradiction of the BC/FS route Rpmmppmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmpp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-124220821981/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15690116199/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((53804466147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10395856037/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-394215629683/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-81997327579/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10818229201/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32648205489/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1006589147657/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7620238729/110000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-111435727/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9193437757/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((11523180549/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((63738224241/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨689, false, (216521493849/440000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨149, false, (503288601/1000000000)⟩, ⟨456, false, (413896156749/1000000000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨389, false, (3412050877/5000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (371721/500000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨345, false, (109990311041/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (407881231281/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (94241703083/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (174402199429/1000000000000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (18219549537/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (47796210721/500000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (72961688459/200000000000)⟩, ⟨36, true, (124220821981/1000000000000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (216521493849/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((216521493849/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (817719925987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((817719925987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (503288601/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((503288601/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (413896156749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((413896156749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (69729978099/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((69729978099/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (3412050877/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3412050877/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (63738224241/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((63738224241/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (109990311041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((109990311041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (35039/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((35039/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8377910781/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8377910781/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51372639237/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51372639237/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (35039/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((35039/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (1399861233/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((1399861233/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (325222791831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((325222791831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174983067467/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174983067467/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (650450178209/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((650450178209/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1675511181/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1675511181/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (749827/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((749827/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (407881231281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((407881231281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (94241703083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-94241703083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (174402199429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-174402199429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (55270021901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55270021901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132533/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132533/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (18219549537/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18219549537/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (15698456297/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-15698456297/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (47796210721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-47796210721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (72961688459/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-72961688459/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (124220821981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-124220821981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (573080321459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-573080321459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (933981749/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-933981749/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44509982817/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44509982817/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (324488819/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-324488819/2000000000))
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
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 6 8 9
def clause : Clause := [[(1,[268, 49]), (-1,[689, 24]), (-1,[289, 46]), (-1,[269, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 2 4 8 9
def clause : Clause := [[(-1,[248, 59]), (-1,[489, 25]), (-1,[289, 45]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 2 4 5 6
def clause : Clause := [[(1,[245, 69]), (-1,[456, 29]), (-1,[256, 49]), (-1,[246, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (-1,[468, 29]), (1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 5 2 6 8 9
def clause : Clause := [[(-1,[268, 459]), (-1,[689, 245]), (1,[289, 456]), (-1,[269, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (1,[246, 89]), (-1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (-1,[256, 89]), (1,[56, 289]), (-1,[26, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(-1,[49, 789]), (-1,[79, 489]), (1,[89, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (-1,[379, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 8 9 0 3 4 6
def clause : Clause := [[(-1,[34, 689]), (1,[346, 89]), (-1,[46, 389]), (-1,[36, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 8 9 0 3 4 7
def clause : Clause := [[(-1,[34, 789]), (1,[347, 89]), (-1,[47, 389]), (-1,[37, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 8 9 0 4 5 6
def clause : Clause := [[(-1,[45, 689]), (1,[456, 89]), (-1,[56, 489]), (-1,[46, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (-1,[679, 24]), (-1,[279, 46]), (1,[269, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 4 5 6 8 9
def clause : Clause := [[(1,[568, 49]), (-1,[689, 45]), (-1,[589, 46]), (-1,[569, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 6 7 0 1 8 9
def clause : Clause := [[(-1,[18, 679]), (-1,[189, 67]), (1,[89, 167]), (-1,[19, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (-1,[78, 679]), (1,[79, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 7 0 4 6 8
def clause : Clause := [[(-1,[46, 278]), (-1,[468, 27]), (1,[68, 247]), (-1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (-1,[67, 479]), (1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (1,[78, 479]), (-1,[79, 478])]]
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
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 74, 44], ⟨45, true, (280241/1000000)⟩⟩, ⟨.polynomial 1, [78, 72, 42], ⟨14, true, (35199/125000)⟩⟩, ⟨.polynomial 2, [24, 79, 39], ⟨69, false, (116439/250000)⟩⟩, ⟨.polynomial 3, [17, 68, 40], ⟨269, false, (20159/40000)⟩⟩, ⟨.polynomial 4, [59, 51, 40], ⟨349, true, (180201/500000)⟩⟩, ⟨.polynomial 5, [91, 75, 89, 81, 28], ⟨29, true, (53099/500000)⟩⟩, ⟨.polynomial 6, [93, 64, 0, 73, 22], ⟨28, true, (100099/1000000)⟩⟩, ⟨.polynomial 7, [60, 55, 59, 58, 13], ⟨356, true, (141969/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (141969/1000000)⟩, ⟨28, true, (100099/1000000)⟩, ⟨29, true, (53099/500000)⟩, ⟨349, true, (180201/500000)⟩, ⟨269, false, (20159/40000)⟩, ⟨69, false, (116439/250000)⟩, ⟨14, true, (35199/125000)⟩, ⟨45, true, (280241/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 45, 85, 71, 30], ⟨246, true, (65537/500000)⟩⟩, ⟨.polynomial 9, [90, 52, 8, 63, 19], ⟨48, true, (61207/500000)⟩⟩, ⟨.polynomial 10, [0, 52, 86, 53, 34], ⟨489, true, (55019/500000)⟩⟩, ⟨.polynomial 11, [67, 54, 65, 56, 21], ⟨148, true, (3811/25000)⟩⟩, ⟨.polynomial 12, [92, 46, 85, 65, 33], ⟨357, true, (45291/250000)⟩⟩, ⟨.polynomial 13, [4, 45, 74, 50, 16], ⟨269, true, (37761/250000)⟩⟩, ⟨.polynomial 13, [5, 46, 75, 51, 10], ⟨456, true, (124047/1000000)⟩⟩, ⟨.polynomial 14, [82, 4, 73, 69, 20], ⟨248, true, (4383/40000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (4383/40000)⟩, ⟨456, true, (124047/1000000)⟩, ⟨269, true, (37761/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨148, true, (3811/25000)⟩, ⟨489, true, (55019/500000)⟩, ⟨48, true, (61207/500000)⟩, ⟨246, true, (65537/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [10, 55, 86, 79, 38], ⟨129, true, (14051/125000)⟩⟩, ⟨.polynomial 16, [11, 54, 93, 3, 31], ⟨69, true, (15349/100000)⟩⟩, ⟨.polynomial 17, [90, 7, 87, 60, 40], ⟨589, true, (113687/1000000)⟩⟩, ⟨.polynomial 18, [1, 45, 88, 47, 19], ⟨79, true, (32033/200000)⟩⟩, ⟨.polynomial 19, [6, 46, 78, 48, 20], ⟨279, true, (159703/1000000)⟩⟩, ⟨.polynomial 20, [89, 98, 13, 107, 82, 102, 45], ⟨236, true, (111269/1000000)⟩⟩, ⟨.polynomial 21, [84, 99, 57, 108, 83, 20, 46], ⟨126, true, (15267/100000)⟩⟩, ⟨.polynomial 22, [84, 99, 55, 109, 83, 100, 47], ⟨269, true, (98373/500000)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨236, true, (111269/1000000)⟩, ⟨279, true, (159703/1000000)⟩, ⟨79, true, (32033/200000)⟩, ⟨589, true, (113687/1000000)⟩, ⟨69, true, (15349/100000)⟩, ⟨129, true, (14051/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [51, 110, 82, 101, 0, 14, 46], ⟨268, true, (159823/1000000)⟩⟩, ⟨.polynomial 24, [57, 106, 73, 24, 77, 102, 47], ⟨356, true, (10101/62500)⟩⟩, ⟨.polynomial 25, [10, 98, 15, 111, 84, 25, 40], ⟨58, true, (34911/125000)⟩⟩, ⟨.polynomial 26, [53, 107, 73, 100, 74, 0, 46], ⟨378, true, (161761/1000000)⟩⟩, ⟨.polynomial 27, [13, 22, 89, 104, 19, 100, 43], ⟨69, true, (16563/100000)⟩⟩, ⟨.polynomial 28, [59, 105, 67, 99, 17, 0, 47], ⟨146, true, (112513/1000000)⟩⟩, ⟨.polynomial 29, [28, 91, 0, 115, 107, 92, 45], ⟨16, true, (58049/500000)⟩⟩, ⟨.polynomial 30, [108, 91, 68, 116, 107, 92, 46], ⟨69, true, (203133/1000000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (203133/1000000)⟩, ⟨16, true, (58049/500000)⟩, ⟨146, true, (112513/1000000)⟩, ⟨69, true, (16563/100000)⟩, ⟨378, true, (161761/1000000)⟩, ⟨58, true, (34911/125000)⟩, ⟨356, true, (10101/62500)⟩, ⟨268, true, (159823/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [109, 92, 69, 117, 108, 93, 29], ⟨245, true, (150467/500000)⟩⟩, ⟨.polynomial 31, [110, 91, 71, 27, 23, 9, 47], ⟨68, true, (112449/1000000)⟩⟩, ⟨.polynomial 32, [64, 97, 72, 17, 22, 10, 45], ⟨146, true, (29963/250000)⟩⟩, ⟨.polynomial 33, [110, 82, 69, 113, 108, 85, 43], ⟨17, true, (115437/1000000)⟩⟩, ⟨.polynomial 34, [27, 83, 95, 31, 100, 84, 52], ⟨467, true, (96381/1000000)⟩⟩, ⟨.polynomial 35, [12, 79, 64, 4, 13, 80, 48], ⟨456, true, (16713/125000)⟩⟩, ⟨.polynomial 36, [64, 3, 65, 78, 66, 26, 40], ⟨678, true, (10187/100000)⟩⟩, ⟨.polynomial 37, [124, 75, 112, 102, 121, 81, 61], ⟨257, true, (107129/1000000)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (107129/1000000)⟩, ⟨678, true, (10187/100000)⟩, ⟨456, true, (16713/125000)⟩, ⟨467, true, (96381/1000000)⟩, ⟨17, true, (115437/1000000)⟩, ⟨146, true, (29963/250000)⟩, ⟨68, true, (112449/1000000)⟩, ⟨245, true, (150467/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨257, true, (107129/1000000)⟩, ⟨678, true, (10187/100000)⟩, ⟨456, true, (16713/125000)⟩, ⟨467, true, (96381/1000000)⟩, ⟨17, true, (115437/1000000)⟩, ⟨146, true, (29963/250000)⟩, ⟨68, true, (112449/1000000)⟩, ⟨69, true, (203133/1000000)⟩, ⟨16, true, (58049/500000)⟩, ⟨378, true, (161761/1000000)⟩, ⟨356, true, (10101/62500)⟩, ⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨236, true, (111269/1000000)⟩, ⟨279, true, (159703/1000000)⟩, ⟨79, true, (32033/200000)⟩, ⟨589, true, (113687/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨248, true, (4383/40000)⟩, ⟨357, true, (45291/250000)⟩, ⟨148, true, (3811/25000)⟩, ⟨489, true, (55019/500000)⟩, ⟨48, true, (61207/500000)⟩, ⟨28, true, (100099/1000000)⟩, ⟨29, true, (53099/500000)⟩, ⟨689, false, (216521493849/440000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨149, false, (503288601/1000000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨389, false, (3412050877/5000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (867467/1000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (407881231281/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (124220821981/1000000000000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 14, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 33, 34, 40, 41, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 82, 83, 85, 87, 88, 89, 91, 93, 94, 96, 97, 98, 99, 101, 103, 106, 107, 109, 110, 113, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [88, 49, 79, 71, 24, 3, 36], ⟨67, true, (102589/1000000)⟩⟩, ⟨.polynomial 39, [75, 50, 58, 72, 18, 4, 37], ⟨167, true, (95321/1000000)⟩⟩, ⟨.polynomial 40, [90, 50, 82, 72, 87, 23, 42], ⟨246, true, (34301/250000)⟩⟩, ⟨.polynomial 41, [90, 51, 75, 79, 88, 19, 36], ⟨56, true, (17807/125000)⟩⟩, ⟨.polynomial 42, [85, 3, 68], ⟨37, true, (319809/1000000)⟩⟩, ⟨.polynomial 43, [85, 1, 7], ⟨45, true, (9229/25000)⟩⟩, ⟨.polynomial 44, [86, 14, 11], ⟨14, true, (6579/20000)⟩⟩, ⟨.polynomial 45, [85, 11, 62], ⟨15, true, (301437/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (301437/1000000)⟩, ⟨14, true, (6579/20000)⟩, ⟨45, true, (9229/25000)⟩, ⟨37, true, (319809/1000000)⟩, ⟨56, true, (17807/125000)⟩, ⟨246, true, (34301/250000)⟩, ⟨167, true, (95321/1000000)⟩, ⟨67, true, (102589/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [86, 23, 60], ⟨59, true, (69233/200000)⟩⟩, ⟨.polynomial 47, [17, 15, 60], ⟨18, true, (321547/1000000)⟩⟩, ⟨.polynomial 48, [9, 16, 11], ⟨78, true, (79227/250000)⟩⟩, ⟨.polynomial 49, [24, 83, 21], ⟨235, true, (73177/200000)⟩⟩, ⟨.polynomial 50, [9, 83, 15], ⟨247, true, (65317/200000)⟩⟩, ⟨.polynomial 51, [32, 75, 65], ⟨359, true, (91791/250000)⟩⟩, ⟨.polynomial 52, [79, 78, 12], ⟨137, true, (281321/1000000)⟩⟩, ⟨.polynomial 53, [24, 77, 62], ⟨389, true, (347761/1000000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (347761/1000000)⟩, ⟨137, true, (281321/1000000)⟩, ⟨359, true, (91791/250000)⟩, ⟨247, true, (65317/200000)⟩, ⟨235, true, (73177/200000)⟩, ⟨78, true, (79227/250000)⟩, ⟨18, true, (321547/1000000)⟩, ⟨59, true, (69233/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [19, 72, 65], ⟨469, true, (282381/1000000)⟩⟩, ⟨.polynomial 55, [72, 71, 15], ⟨156, true, (281321/1000000)⟩⟩, ⟨.polynomial 56, [19, 67, 65], ⟨689, true, (28787/100000)⟩⟩, ⟨.polynomial 57, [7, 56], ⟨234, true, (1191/10000)⟩⟩, ⟨.polynomial 58, [2, 48], ⟨146, true, (127917/1000000)⟩⟩, ⟨.polynomial 59, [13], ⟨13, true, (301437/1000000)⟩⟩, ⟨.polynomial 60, [83], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 61, [89], ⟨345, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301437/1000000)⟩, ⟨146, true, (127917/1000000)⟩, ⟨234, true, (1191/10000)⟩, ⟨689, true, (28787/100000)⟩, ⟨156, true, (281321/1000000)⟩, ⟨469, true, (282381/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [70, 87, 31, 105, 18, 93, 83], ⟨456, true, (134327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [70, 0, 21, 105, 108, 107], ⟨36, true, (69473/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [71, 1, 22, 106, 115, 6, 14], ⟨236, true, (2112/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [72, 2, 23, 107, 71, 86], ⟨469, false, (107869/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [72, 11, 35, 108, 51, 46, 98], ⟨268, true, (84163/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 84, 33, 107, 112, 98, 97], ⟨347, true, (40117/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [73, 85, 34, 108, 52, 90, 50], ⟨478, true, (13213/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 83, 46, 109, 116, 103, 42], ⟨267, true, (107833/1000000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (107833/1000000)⟩, ⟨478, true, (13213/125000)⟩, ⟨347, true, (40117/200000)⟩, ⟨268, true, (84163/500000)⟩, ⟨469, false, (107869/200000)⟩, ⟨236, true, (2112/15625)⟩, ⟨36, true, (69473/500000)⟩, ⟨456, true, (134327/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [72, 13, 39, 38, 26, 92, 91], ⟨456, true, (22983/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [73, 80, 48, 22, 11, 64, 63], ⟨137, false, (113111/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [74, 81, 49, 23, 28, 94, 93], ⟨457, true, (61177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,9, false⟩, [75, 82, 50, 24, 114, 56], ⟨479, true, (93913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [75, 46, 108, 9, 120, 31, 114], ⟨67, true, (30343/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 4, 109, 34, 123, 30, 29], ⟨16, true, (20781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [75, 5, 110, 35, 62, 117, 29], ⟨69, true, (11657/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 22, 50, 36, 114, 106, 23], ⟨368, true, (132903/1000000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (132903/1000000)⟩, ⟨69, true, (11657/50000)⟩, ⟨16, true, (20781/125000)⟩, ⟨67, true, (30343/250000)⟩, ⟨479, true, (93913/1000000)⟩, ⟨457, true, (61177/500000)⟩, ⟨137, false, (113111/200000)⟩, ⟨456, true, (22983/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (132903/1000000)⟩, ⟨69, true, (11657/50000)⟩, ⟨16, true, (20781/125000)⟩, ⟨67, true, (30343/250000)⟩, ⟨479, true, (93913/1000000)⟩, ⟨457, true, (61177/500000)⟩, ⟨137, false, (113111/200000)⟩, ⟨456, true, (22983/125000)⟩, ⟨267, true, (107833/1000000)⟩, ⟨478, true, (13213/125000)⟩, ⟨347, true, (40117/200000)⟩, ⟨268, true, (84163/500000)⟩, ⟨469, false, (107869/200000)⟩, ⟨236, true, (2112/15625)⟩, ⟨36, true, (69473/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301437/1000000)⟩, ⟨146, true, (127917/1000000)⟩, ⟨689, true, (28787/100000)⟩, ⟨156, true, (281321/1000000)⟩, ⟨389, true, (347761/1000000)⟩, ⟨137, true, (281321/1000000)⟩, ⟨359, true, (91791/250000)⟩, ⟨247, true, (65317/200000)⟩, ⟨18, true, (321547/1000000)⟩, ⟨56, true, (17807/125000)⟩, ⟨246, true, (34301/250000)⟩, ⟨167, true, (95321/1000000)⟩, ⟨257, true, (107129/1000000)⟩, ⟨356, true, (10101/62500)⟩, ⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨279, true, (159703/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨248, true, (4383/40000)⟩, ⟨357, true, (45291/250000)⟩, ⟨148, true, (3811/25000)⟩, ⟨48, true, (61207/500000)⟩, ⟨29, true, (53099/500000)⟩, ⟨689, false, (216521493849/440000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨149, false, (503288601/1000000000)⟩, ⟨389, false, (3412050877/5000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 30, 36, 37, 38, 40, 50, 51, 52, 54, 57, 58, 59, 60, 62, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 95, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 126, 127, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 4, 33, 24, 80, 73, 21], ⟨378, true, (187981/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [48, 62, 12, 33, 25, 66, 10], ⟨467, true, (30311/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [47, 22, 73, 32, 93, 91, 90], ⟨26, true, (102117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 67, 25, 39, 94, 92, 91], ⟨27, true, (60289/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 32, 74, 75, 77, 41, 13], ⟨468, true, (104863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,4, true⟩, [48, 63, 73, 4, 92, 43, 61], ⟨47, false, (552001/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [49, 64, 74, 5, 23, 31, 88], ⟨17, true, (19069/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 67, 11, 72, 2, 68, 26], ⟨678, true, (131201/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (131201/1000000)⟩, ⟨17, true, (19069/125000)⟩, ⟨47, false, (552001/1000000)⟩, ⟨468, true, (104863/1000000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨467, true, (30311/250000)⟩, ⟨378, true, (187981/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [20, 67, 12, 6, 87, 40, 42], ⟨127, true, (5833/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [49, 67, 68, 1, 10, 90], ⟨79, true, (87609/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [50, 68, 69, 2, 41, 86], ⟨279, true, (8417/50000)⟩⟩, ⟨.polynomial 62, [25, 14, 81], ⟨37, true, (176659/500000)⟩⟩, ⟨.polynomial 0, [97, 38, 19], ⟨45, true, (10483/25000)⟩⟩, ⟨.polynomial 1, [98, 15, 31], ⟨14, true, (77433/200000)⟩⟩, ⟨.polynomial 63, [99, 17, 12], ⟨47, true, (5244/15625)⟩⟩, ⟨.polynomial 64, [98, 8, 79], ⟨15, true, (42319/125000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (42319/125000)⟩, ⟨47, true, (5244/15625)⟩, ⟨14, true, (77433/200000)⟩, ⟨45, true, (10483/25000)⟩, ⟨37, true, (176659/500000)⟩, ⟨279, true, (8417/50000)⟩, ⟨79, true, (87609/500000)⟩, ⟨127, true, (5833/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [99, 6, 78], ⟨59, true, (180609/500000)⟩⟩, ⟨.polynomial 66, [69, 7, 75], ⟨78, false, (75837/125000)⟩⟩, ⟨.polynomial 67, [31, 26, 88], ⟨237, true, (336001/1000000)⟩⟩, ⟨.polynomial 68, [32, 50, 88], ⟨239, true, (212457/500000)⟩⟩, ⟨.polynomial 69, [47, 97, 27], ⟨245, true, (103517/250000)⟩⟩, ⟨.polynomial 70, [50, 12, 85], ⟨125, true, (77357/200000)⟩⟩, ⟨.polynomial 71, [51, 11, 84], ⟨259, true, (368469/1000000)⟩⟩, ⟨.polynomial 4, [33, 91, 27], ⟨349, true, (193749/500000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (193749/500000)⟩, ⟨259, true, (368469/1000000)⟩, ⟨125, true, (77357/200000)⟩, ⟨245, true, (103517/250000)⟩, ⟨239, true, (212457/500000)⟩, ⟨237, true, (336001/1000000)⟩, ⟨78, false, (75837/125000)⟩, ⟨59, true, (180609/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [95, 24, 85], ⟨138, true, (318903/1000000)⟩⟩, ⟨.polynomial 73, [24, 93, 83], ⟨389, true, (373981/1000000)⟩⟩, ⟨.polynomial 74, [31, 91, 90], ⟨145, true, (154177/500000)⟩⟩, ⟨.polynomial 75, [92, 31, 87], ⟨149, true, (279913/1000000)⟩⟩, ⟨.polynomial 76, [26, 32, 87], ⟨469, true, (308157/1000000)⟩⟩, ⟨.polynomial 77, [21, 88, 87], ⟨689, true, (317201/1000000)⟩⟩, ⟨.polynomial 78, [110, 108, 10, 65, 76], ⟨234, true, (7927/62500)⟩⟩, ⟨.polynomial 79, [106, 6, 104, 103, 47], ⟨358, true, (148137/1000000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (148137/1000000)⟩, ⟨234, true, (7927/62500)⟩, ⟨689, true, (317201/1000000)⟩, ⟨469, true, (308157/1000000)⟩, ⟨149, true, (279913/1000000)⟩, ⟨145, true, (154177/500000)⟩, ⟨389, true, (373981/1000000)⟩, ⟨138, true, (318903/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨358, true, (148137/1000000)⟩, ⟨234, true, (7927/62500)⟩, ⟨689, true, (317201/1000000)⟩, ⟨469, true, (308157/1000000)⟩, ⟨149, true, (279913/1000000)⟩, ⟨145, true, (154177/500000)⟩, ⟨389, true, (373981/1000000)⟩, ⟨349, true, (193749/500000)⟩, ⟨259, true, (368469/1000000)⟩, ⟨125, true, (77357/200000)⟩, ⟨245, true, (103517/250000)⟩, ⟨237, true, (336001/1000000)⟩, ⟨78, false, (75837/125000)⟩, ⟨59, true, (180609/500000)⟩, ⟨15, true, (42319/125000)⟩, ⟨47, true, (5244/15625)⟩, ⟨14, true, (77433/200000)⟩, ⟨45, true, (10483/25000)⟩, ⟨37, true, (176659/500000)⟩, ⟨279, true, (8417/50000)⟩, ⟨79, true, (87609/500000)⟩, ⟨678, true, (131201/1000000)⟩, ⟨17, true, (19069/125000)⟩, ⟨47, false, (552001/1000000)⟩, ⟨468, true, (104863/1000000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨69, true, (11657/50000)⟩, ⟨16, true, (20781/125000)⟩, ⟨67, true, (30343/250000)⟩, ⟨267, true, (107833/1000000)⟩, ⟨36, true, (69473/500000)⟩, ⟨345, false, (153/500)⟩, ⟨156, true, (281321/1000000)⟩, ⟨137, true, (281321/1000000)⟩, ⟨359, true, (91791/250000)⟩, ⟨56, true, (17807/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨149, false, (503288601/1000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 33, 34, 35, 40, 46, 47, 52, 54, 55, 58, 68, 71, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [82, 63, 17, 69, 32], ⟨48, true, (109137/500000)⟩⟩, ⟨.polynomial 80, [2, 64, 11, 70, 33], ⟨248, true, (164391/1000000)⟩⟩, ⟨.polynomial 11, [72, 65, 71, 7, 34], ⟨148, true, (228097/1000000)⟩⟩, ⟨.polynomial 81, [72, 65, 10, 66, 35], ⟨489, true, (146033/1000000)⟩⟩, ⟨.polynomial 82, [72, 67, 4, 9, 43], ⟨345, true, (13479/100000)⟩⟩, ⟨.polynomial 83, [5, 67, 40, 68, 37], ⟨589, true, (156611/1000000)⟩⟩, ⟨.polynomial 15, [44, 10, 83, 79, 58], ⟨129, true, (28131/250000)⟩⟩, ⟨.polynomial 84, [86, 61, 27, 3, 55], ⟨479, true, (20603/200000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (20603/200000)⟩, ⟨129, true, (28131/250000)⟩, ⟨589, true, (156611/1000000)⟩, ⟨345, true, (13479/100000)⟩, ⟨489, true, (146033/1000000)⟩, ⟨148, true, (228097/1000000)⟩, ⟨248, true, (164391/1000000)⟩, ⟨48, true, (109137/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [74, 93, 38, 90, 19, 88, 31], ⟨236, true, (17791/125000)⟩⟩, ⟨.polynomial 21, [18, 89, 42, 94, 81, 25, 62], ⟨126, true, (170463/1000000)⟩⟩, ⟨.polynomial 22, [82, 89, 69, 95, 18, 90, 63], ⟨269, true, (41761/200000)⟩⟩, ⟨.polynomial 23, [13, 96, 82, 91, 0, 10, 63], ⟨268, true, (1543/8000)⟩⟩, ⟨.polynomial 86, [66, 94, 18, 27, 76, 11, 64], ⟨378, true, (20723/100000)⟩⟩, ⟨.polynomial 87, [68, 30, 5, 49, 16, 91, 62], ⟨467, true, (5063/40000)⟩⟩, ⟨.polynomial 28, [71, 93, 38, 91, 11, 41, 62], ⟨146, true, (145697/1000000)⟩⟩, ⟨.polynomial 31, [95, 86, 39, 53, 14, 4, 60], ⟨68, true, (69211/500000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (69211/500000)⟩, ⟨146, true, (145697/1000000)⟩, ⟨467, true, (5063/40000)⟩, ⟨378, true, (20723/100000)⟩, ⟨268, true, (1543/8000)⟩, ⟨269, true, (41761/200000)⟩, ⟨126, true, (170463/1000000)⟩, ⟨236, true, (17791/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 88, [79, 50, 16, 77, 85, 76, 48], ⟨178, true, (79393/500000)⟩⟩, ⟨.polynomial 39, [91, 72, 21, 47, 10, 3, 62], ⟨167, true, (104049/1000000)⟩⟩, ⟨.polynomial 40, [103, 20, 98, 89, 44, 14, 66], ⟨246, true, (37409/250000)⟩⟩, ⟨.polynomial 41, [103, 21, 91, 95, 45, 13, 61], ⟨56, true, (156407/1000000)⟩⟩, ⟨.polynomial 89, [102, 22, 100, 26, 51, 16, 68], ⟨346, true, (171301/1000000)⟩⟩, ⟨.polynomial 90, [103, 75, 36, 27, 39, 17, 69], ⟨347, true, (1171/5000)⟩⟩, ⟨.polynomial 91, [39, 24, 2, 18, 102, 16, 70], ⟨456, true, (97389/500000)⟩⟩, ⟨.polynomial 43, [103, 3, 0], ⟨45, true, (88837/200000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (88837/200000)⟩, ⟨456, true, (97389/500000)⟩, ⟨347, true, (1171/5000)⟩, ⟨346, true, (171301/1000000)⟩, ⟨56, true, (156407/1000000)⟩, ⟨246, true, (37409/250000)⟩, ⟨167, true, (104049/1000000)⟩, ⟨178, true, (79393/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [104, 52, 9], ⟨14, true, (80989/200000)⟩⟩, ⟨.polynomial 92, [105, 54, 11], ⟨47, true, (340947/1000000)⟩⟩, ⟨.polynomial 47, [54, 10, 83], ⟨18, true, (39767/100000)⟩⟩, ⟨.polynomial 48, [56, 11, 48], ⟨78, true, (78199/200000)⟩⟩, ⟨.polynomial 93, [19, 58, 94], ⟨237, true, (343161/1000000)⟩⟩, ⟨.polynomial 50, [10, 59, 15], ⟨247, true, (96011/250000)⟩⟩, ⟨.polynomial 94, [19, 72, 32], ⟨268, false, (349969/1000000)⟩⟩, ⟨.polynomial 94, [19, 20, 33], ⟨289, true, (718881/1000000)⟩⟩]
def state17 : List Endpoint := [⟨289, true, (718881/1000000)⟩, ⟨268, false, (349969/1000000)⟩, ⟨247, true, (96011/250000)⟩, ⟨237, true, (343161/1000000)⟩, ⟨78, true, (78199/200000)⟩, ⟨18, true, (39767/100000)⟩, ⟨47, true, (340947/1000000)⟩, ⟨14, true, (80989/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [20, 21, 74], ⟨689, false, (94859/200000)⟩⟩, ⟨.polynomial 95, [11, 97, 25], ⟨349, true, (86043/200000)⟩⟩, ⟨.polynomial 52, [101, 100, 16], ⟨137, true, (290049/1000000)⟩⟩, ⟨.polynomial 53, [22, 99, 89], ⟨389, true, (39323/100000)⟩⟩, ⟨.polynomial 54, [22, 28, 91], ⟨469, true, (32259/100000)⟩⟩, ⟨.polynomial 96, [20, 93, 91], ⟨189, true, (172393/500000)⟩⟩, ⟨.polynomial 59, [52], ⟨13, true, (42319/125000)⟩⟩, ⟨.polynomial 60, [44], ⟨134, false, (345823/500000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (345823/500000)⟩, ⟨13, true, (42319/125000)⟩, ⟨189, true, (172393/500000)⟩, ⟨469, true, (32259/100000)⟩, ⟨389, true, (39323/100000)⟩, ⟨137, true, (290049/1000000)⟩, ⟨349, true, (86043/200000)⟩, ⟨689, false, (94859/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨134, false, (345823/500000)⟩, ⟨13, true, (42319/125000)⟩, ⟨189, true, (172393/500000)⟩, ⟨469, true, (32259/100000)⟩, ⟨389, true, (39323/100000)⟩, ⟨137, true, (290049/1000000)⟩, ⟨349, true, (86043/200000)⟩, ⟨689, false, (94859/200000)⟩, ⟨289, true, (718881/1000000)⟩, ⟨268, false, (349969/1000000)⟩, ⟨247, true, (96011/250000)⟩, ⟨237, true, (343161/1000000)⟩, ⟨78, true, (78199/200000)⟩, ⟨18, true, (39767/100000)⟩, ⟨47, true, (340947/1000000)⟩, ⟨14, true, (80989/200000)⟩, ⟨45, true, (88837/200000)⟩, ⟨456, true, (97389/500000)⟩, ⟨346, true, (171301/1000000)⟩, ⟨56, true, (156407/1000000)⟩, ⟨246, true, (37409/250000)⟩, ⟨167, true, (104049/1000000)⟩, ⟨178, true, (79393/500000)⟩, ⟨68, true, (69211/500000)⟩, ⟨146, true, (145697/1000000)⟩, ⟨268, true, (1543/8000)⟩, ⟨269, true, (41761/200000)⟩, ⟨126, true, (170463/1000000)⟩, ⟨479, true, (20603/200000)⟩, ⟨345, true, (13479/100000)⟩, ⟨148, true, (228097/1000000)⟩, ⟨248, true, (164391/1000000)⟩, ⟨48, true, (109137/500000)⟩, ⟨689, true, (317201/1000000)⟩, ⟨78, false, (75837/125000)⟩, ⟨59, true, (180609/500000)⟩, ⟨15, true, (42319/125000)⟩, ⟨279, true, (8417/50000)⟩, ⟨79, true, (87609/500000)⟩, ⟨678, true, (131201/1000000)⟩, ⟨17, true, (19069/125000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨69, true, (11657/50000)⟩, ⟨67, true, (30343/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (91791/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨149, false, (503288601/1000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 35, 37, 38, 39, 42, 52, 53, 54, 59, 60, 61, 62, 65, 66, 67, 69, 72, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 61, [29], ⟨135, false, (86521/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 18, 20, 88, 90, 89], ⟨36, true, (144989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [63, 30, 40, 16, 3, 2, 52], ⟨137, false, (135721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 72, 43, 88, 35, 75, 33], ⟨478, true, (130227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [62, 71, 42, 89, 46, 84, 30], ⟨267, true, (110861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [39, 44, 28, 49, 98, 16, 87], ⟨236, true, (37519/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [40, 45, 29, 50, 90, 71, 8], ⟨169, true, (14337/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [64, 40, 50, 30, 23, 79, 78], ⟨456, true, (110161/500000)⟩⟩]
def state19 : List Endpoint := [⟨456, true, (110161/500000)⟩, ⟨169, true, (14337/100000)⟩, ⟨236, true, (37519/250000)⟩, ⟨267, true, (110861/1000000)⟩, ⟨478, true, (130227/1000000)⟩, ⟨137, false, (135721/250000)⟩, ⟨36, true, (144989/1000000)⟩, ⟨135, false, (86521/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [65, 71, 46, 20, 24, 80, 79], ⟨457, true, (130329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 1, 89, 29, 99, 24, 45], ⟨16, true, (23537/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [65, 2, 90, 30, 51, 24, 95], ⟨67, true, (16903/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [66, 3, 91, 31, 59, 97, 46], ⟨69, true, (30091/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 15, 38, 32, 94, 90, 16], ⟨368, true, (28857/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 41, 50, 23, 95, 91, 17], ⟨378, true, (112313/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 80, 39, 41, 24, 84, 10], ⟨467, true, (66441/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,4, true⟩, [66, 48, 41, 40, 107, 47, 76], ⟨46, false, (2799/12500)⟩⟩]
def state20 : List Endpoint := [⟨46, false, (2799/12500)⟩, ⟨467, true, (66441/500000)⟩, ⟨378, true, (112313/500000)⟩, ⟨368, true, (28857/200000)⟩, ⟨69, true, (30091/125000)⟩, ⟨67, true, (16903/125000)⟩, ⟨16, true, (23537/125000)⟩, ⟨457, true, (130329/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [67, 49, 42, 41, 47, 70], ⟨246, false, (4856/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 41, 93, 35, 110, 109, 107], ⟨26, true, (10231/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 87, 23, 65, 111, 109, 108], ⟨27, true, (30377/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [16, 40, 94, 95, 97, 49, 15], ⟨468, true, (3063/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 85, 48, 90, 0, 86, 53], ⟨678, true, (139883/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [28, 84, 85, 0, 5, 53, 82], ⟨47, false, (63791/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [29, 85, 86, 1, 12, 35, 106], ⟨17, true, (6857/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [30, 86, 87, 2, 11, 106], ⟨79, true, (183281/1000000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (183281/1000000)⟩, ⟨17, true, (6857/40000)⟩, ⟨47, false, (63791/125000)⟩, ⟨678, true, (139883/1000000)⟩, ⟨468, true, (3063/25000)⟩, ⟨27, true, (30377/250000)⟩, ⟨26, true, (10231/100000)⟩, ⟨246, false, (4856/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨79, true, (183281/1000000)⟩, ⟨17, true, (6857/40000)⟩, ⟨47, false, (63791/125000)⟩, ⟨678, true, (139883/1000000)⟩, ⟨468, true, (3063/25000)⟩, ⟨27, true, (30377/250000)⟩, ⟨26, true, (10231/100000)⟩, ⟨246, false, (4856/15625)⟩, ⟨467, true, (66441/500000)⟩, ⟨378, true, (112313/500000)⟩, ⟨368, true, (28857/200000)⟩, ⟨69, true, (30091/125000)⟩, ⟨67, true, (16903/125000)⟩, ⟨16, true, (23537/125000)⟩, ⟨457, true, (130329/1000000)⟩, ⟨456, true, (110161/500000)⟩, ⟨169, true, (14337/100000)⟩, ⟨236, true, (37519/250000)⟩, ⟨267, true, (110861/1000000)⟩, ⟨36, true, (144989/1000000)⟩, ⟨134, false, (345823/500000)⟩, ⟨189, true, (172393/500000)⟩, ⟨349, true, (86043/200000)⟩, ⟨689, false, (94859/200000)⟩, ⟨289, true, (718881/1000000)⟩, ⟨268, false, (349969/1000000)⟩, ⟨346, true, (171301/1000000)⟩, ⟨56, true, (156407/1000000)⟩, ⟨246, true, (37409/250000)⟩, ⟨178, true, (79393/500000)⟩, ⟨68, true, (69211/500000)⟩, ⟨268, true, (1543/8000)⟩, ⟨269, true, (41761/200000)⟩, ⟨479, true, (20603/200000)⟩, ⟨345, true, (13479/100000)⟩, ⟨248, true, (164391/1000000)⟩, ⟨689, true, (317201/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (91791/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 30, 31, 32, 33, 42, 43, 44, 46, 47, 49, 50, 52, 53, 55, 57, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [23, 51, 52, 3, 7, 35, 43], ⟨247, false, (561157/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [24, 52, 53, 4, 26, 42], ⟨278, false, (300537/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [25, 53, 54, 5, 34, 26], ⟨279, true, (181901/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [26, 54, 55, 6, 19, 24], ⟨179, true, (95717/1000000)⟩⟩, ⟨.polynomial 62, [23, 16, 66], ⟨37, true, (373213/1000000)⟩⟩, ⟨.polynomial 0, [78, 32, 20], ⟨45, true, (469729/1000000)⟩⟩, ⟨.polynomial 63, [79, 18, 14], ⟨47, true, (180553/500000)⟩⟩, ⟨.polynomial 64, [78, 8, 63], ⟨15, true, (14297/40000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (14297/40000)⟩, ⟨47, true, (180553/500000)⟩, ⟨45, true, (469729/1000000)⟩, ⟨37, true, (373213/1000000)⟩, ⟨179, true, (95717/1000000)⟩, ⟨279, true, (181901/1000000)⟩, ⟨278, false, (300537/500000)⟩, ⟨247, false, (561157/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 97, [21, 38, 61], ⟨18, true, (209859/500000)⟩⟩, ⟨.polynomial 98, [39, 20, 45], ⟨89, true, (696351/1000000)⟩⟩, ⟨.polynomial 67, [27, 28, 72], ⟨237, true, (353937/1000000)⟩⟩, ⟨.polynomial 68, [28, 43, 72], ⟨239, true, (451881/1000000)⟩⟩, ⟨.polynomial 69, [40, 79, 27], ⟨245, true, (231479/500000)⟩⟩, ⟨.polynomial 99, [41, 31, 21], ⟨247, true, (393379/1000000)⟩⟩, ⟨.polynomial 100, [32, 45, 17], ⟨278, true, (443619/1000000)⟩⟩, ⟨.polynomial 101, [56, 0, 66], ⟨279, false, (84839/250000)⟩⟩]
def state23 : List Endpoint := [⟨279, false, (84839/250000)⟩, ⟨278, true, (443619/1000000)⟩, ⟨247, true, (393379/1000000)⟩, ⟨245, true, (231479/500000)⟩, ⟨239, true, (451881/1000000)⟩, ⟨237, true, (353937/1000000)⟩, ⟨89, true, (696351/1000000)⟩, ⟨18, true, (209859/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [79, 26, 69], ⟨138, true, (66057/200000)⟩⟩, ⟨.polynomial 73, [26, 77, 68], ⟨389, true, (205313/500000)⟩⟩, ⟨.polynomial 74, [32, 75, 74], ⟨145, true, (316329/1000000)⟩⟩, ⟨.polynomial 102, [48, 15, 70], ⟨189, true, (347503/1000000)⟩⟩, ⟨.polynomial 77, [23, 72, 71], ⟨689, true, (325883/1000000)⟩⟩, ⟨.polynomial 78, [90, 89, 9, 56, 62], ⟨234, true, (158483/1000000)⟩⟩, ⟨.polynomial 79, [56, 5, 87, 86, 42], ⟨358, true, (157683/1000000)⟩⟩, ⟨.polynomial 9, [98, 82, 17, 88, 60], ⟨48, true, (46719/200000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (46719/200000)⟩, ⟨358, true, (157683/1000000)⟩, ⟨234, true, (158483/1000000)⟩, ⟨689, true, (325883/1000000)⟩, ⟨189, true, (347503/1000000)⟩, ⟨145, true, (316329/1000000)⟩, ⟨389, true, (205313/500000)⟩, ⟨138, true, (66057/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 80, [2, 83, 11, 89, 61], ⟨248, true, (188869/1000000)⟩⟩, ⟨.polynomial 11, [91, 84, 90, 6, 62], ⟨148, true, (230521/1000000)⟩⟩, ⟨.polynomial 81, [91, 84, 48, 85, 63], ⟨489, true, (19877/125000)⟩⟩, ⟨.polynomial 103, [101, 86, 21, 4, 75], ⟨345, true, (145573/1000000)⟩⟩, ⟨.polynomial 83, [5, 86, 66, 87, 65], ⟨589, true, (19939/125000)⟩⟩, ⟨.polynomial 104, [15, 81, 47, 62, 13], ⟨467, true, (141457/1000000)⟩⟩, ⟨.polynomial 105, [48, 81, 15, 82, 14], ⟨678, true, (75977/500000)⟩⟩, ⟨.polynomial 84, [103, 82, 31, 4, 77], ⟨479, true, (107081/1000000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (107081/1000000)⟩, ⟨678, true, (75977/500000)⟩, ⟨467, true, (141457/1000000)⟩, ⟨589, true, (19939/125000)⟩, ⟨345, true, (145573/1000000)⟩, ⟨489, true, (19877/125000)⟩, ⟨148, true, (230521/1000000)⟩, ⟨248, true, (188869/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨479, true, (107081/1000000)⟩, ⟨678, true, (75977/500000)⟩, ⟨467, true, (141457/1000000)⟩, ⟨589, true, (19939/125000)⟩, ⟨345, true, (145573/1000000)⟩, ⟨489, true, (19877/125000)⟩, ⟨148, true, (230521/1000000)⟩, ⟨248, true, (188869/1000000)⟩, ⟨48, true, (46719/200000)⟩, ⟨689, true, (325883/1000000)⟩, ⟨189, true, (347503/1000000)⟩, ⟨145, true, (316329/1000000)⟩, ⟨389, true, (205313/500000)⟩, ⟨237, true, (353937/1000000)⟩, ⟨89, true, (696351/1000000)⟩, ⟨18, true, (209859/500000)⟩, ⟨15, true, (14297/40000)⟩, ⟨47, true, (180553/500000)⟩, ⟨45, true, (469729/1000000)⟩, ⟨37, true, (373213/1000000)⟩, ⟨279, true, (181901/1000000)⟩, ⟨278, false, (300537/500000)⟩, ⟨247, false, (561157/1000000)⟩, ⟨47, false, (63791/125000)⟩, ⟨468, true, (3063/25000)⟩, ⟨27, true, (30377/250000)⟩, ⟨26, true, (10231/100000)⟩, ⟨69, true, (30091/125000)⟩, ⟨67, true, (16903/125000)⟩, ⟨16, true, (23537/125000)⟩, ⟨267, true, (110861/1000000)⟩, ⟨689, false, (94859/200000)⟩, ⟨289, true, (718881/1000000)⟩, ⟨346, true, (171301/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (91791/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 36, 37, 38, 43, 44, 45, 50, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [27, 47, 14, 48, 31], ⟨79, true, (91871/500000)⟩⟩, ⟨.polynomial 106, [31, 67, 49, 72, 21, 68, 24], ⟨269, true, (53369/250000)⟩⟩, ⟨.polynomial 23, [11, 73, 34, 69, 0, 10, 48], ⟨268, true, (5061/25000)⟩⟩, ⟨.polynomial 86, [50, 71, 15, 20, 59, 11, 49], ⟨378, true, (118053/500000)⟩⟩, ⟨.polynomial 107, [13, 22, 7, 71, 55, 12, 50], ⟨568, true, (17389/62500)⟩⟩, ⟨.polynomial 28, [54, 71, 29, 69, 11, 32, 48], ⟨146, true, (150219/1000000)⟩⟩, ⟨.polynomial 108, [74, 36, 39, 31, 73, 19, 28], ⟨36, true, (77397/500000)⟩⟩, ⟨.polynomial 31, [74, 39, 31, 44, 15, 5, 47], ⟨68, true, (74051/500000)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (74051/500000)⟩, ⟨36, true, (77397/500000)⟩, ⟨146, true, (150219/1000000)⟩, ⟨568, true, (17389/62500)⟩, ⟨378, true, (118053/500000)⟩, ⟨268, true, (5061/25000)⟩, ⟨269, true, (53369/250000)⟩, ⟨79, true, (91871/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 109, [23, 56, 18, 36, 72, 9, 51], ⟨167, true, (4579/40000)⟩⟩, ⟨.polynomial 40, [80, 18, 76, 41, 35, 14, 52], ⟨246, true, (155441/1000000)⟩⟩, ⟨.polynomial 41, [80, 19, 72, 24, 36, 13, 48], ⟨56, true, (31759/200000)⟩⟩, ⟨.polynomial 89, [79, 20, 78, 23, 4, 16, 54], ⟨346, true, (2861/15625)⟩⟩, ⟨.polynomial 90, [80, 59, 29, 24, 31, 17, 55], ⟨347, true, (269079/1000000)⟩⟩, ⟨.polynomial 91, [31, 22, 2, 18, 80, 16, 56], ⟨456, true, (110389/500000)⟩⟩, ⟨.polynomial 43, [81, 3, 0], ⟨45, true, (472573/1000000)⟩⟩, ⟨.polynomial 44, [82, 44, 9], ⟨14, true, (86303/200000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (86303/200000)⟩, ⟨45, true, (472573/1000000)⟩, ⟨456, true, (110389/500000)⟩, ⟨347, true, (269079/1000000)⟩, ⟨346, true, (2861/15625)⟩, ⟨56, true, (31759/200000)⟩, ⟨246, true, (155441/1000000)⟩, ⟨167, true, (4579/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [45, 8, 65], ⟨18, true, (214699/500000)⟩⟩, ⟨.polynomial 48, [45, 9, 18], ⟨78, true, (5441/12500)⟩⟩, ⟨.polynomial 110, [10, 45, 27], ⟨89, true, (714713/1000000)⟩⟩, ⟨.polynomial 94, [16, 17, 57], ⟨689, false, (460059/1000000)⟩⟩, ⟨.polynomial 52, [78, 77, 11], ⟨137, true, (12019/40000)⟩⟩, ⟨.polynomial 53, [17, 77, 68], ⟨389, true, (211053/500000)⟩⟩, ⟨.polynomial 54, [24, 22, 70], ⟨469, true, (170769/500000)⟩⟩, ⟨.polynomial 56, [24, 71, 70], ⟨689, true, (168977/500000)⟩⟩]
def state28 : List Endpoint := [⟨689, true, (168977/500000)⟩, ⟨469, true, (170769/500000)⟩, ⟨389, true, (211053/500000)⟩, ⟨137, true, (12019/40000)⟩, ⟨689, false, (460059/1000000)⟩, ⟨89, true, (714713/1000000)⟩, ⟨78, true, (5441/12500)⟩, ⟨18, true, (214699/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [35], ⟨134, false, (683671/1000000)⟩⟩, ⟨.polynomial 61, [29], ⟨135, false, (854427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 76, 25, 91, 52, 88, 24], ⟨267, true, (27889/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 3, 54, 19, 12, 82, 81], ⟨456, true, (119809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [71, 75, 27, 10, 13, 83, 82], ⟨457, true, (133347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,9, false⟩, [72, 76, 28, 11, 95, 34], ⟨479, true, (26791/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 2, 92, 20, 99, 14, 46], ⟨16, true, (99097/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 8, 29, 21, 94, 91, 9], ⟨368, true, (151399/1000000)⟩⟩]
def state29 : List Endpoint := [⟨368, true, (151399/1000000)⟩, ⟨16, true, (99097/500000)⟩, ⟨479, true, (26791/250000)⟩, ⟨457, true, (133347/1000000)⟩, ⟨456, true, (119809/500000)⟩, ⟨267, true, (27889/250000)⟩, ⟨135, false, (854427/1000000)⟩, ⟨134, false, (683671/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨368, true, (151399/1000000)⟩, ⟨16, true, (99097/500000)⟩, ⟨479, true, (26791/250000)⟩, ⟨457, true, (133347/1000000)⟩, ⟨456, true, (119809/500000)⟩, ⟨267, true, (27889/250000)⟩, ⟨135, false, (854427/1000000)⟩, ⟨134, false, (683671/1000000)⟩, ⟨689, true, (168977/500000)⟩, ⟨469, true, (170769/500000)⟩, ⟨137, true, (12019/40000)⟩, ⟨689, false, (460059/1000000)⟩, ⟨89, true, (714713/1000000)⟩, ⟨78, true, (5441/12500)⟩, ⟨18, true, (214699/500000)⟩, ⟨347, true, (269079/1000000)⟩, ⟨346, true, (2861/15625)⟩, ⟨56, true, (31759/200000)⟩, ⟨246, true, (155441/1000000)⟩, ⟨68, true, (74051/500000)⟩, ⟨146, true, (150219/1000000)⟩, ⟨568, true, (17389/62500)⟩, ⟨268, true, (5061/25000)⟩, ⟨269, true, (53369/250000)⟩, ⟨79, true, (91871/500000)⟩, ⟨678, true, (75977/500000)⟩, ⟨467, true, (141457/1000000)⟩, ⟨345, true, (145573/1000000)⟩, ⟨248, true, (188869/1000000)⟩, ⟨48, true, (46719/200000)⟩, ⟨278, false, (300537/500000)⟩, ⟨27, true, (30377/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (91791/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨239, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 33, 34, 36, 39, 40, 53, 57, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [37, 21, 22, 58, 31, 61, 13], ⟨67, true, (2209/15625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [31, 26, 23, 6, 36, 25, 13], ⟨69, true, (245251/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,4, true⟩, [38, 10, 25, 24, 69, 31, 45], ⟨46, false, (11929/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [39, 11, 26, 25, 31, 41], ⟨246, false, (139259/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [40, 12, 27, 26, 40], ⟨268, false, (64909/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 25, 59, 21, 73, 72, 70], ⟨26, true, (102419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 55, 16, 40, 74, 72, 71], ⟨27, true, (24581/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [18, 51, 52, 32, 4, 36, 50], ⟨47, false, (490417/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, false, (490417/1000000)⟩, ⟨27, true, (24581/200000)⟩, ⟨26, true, (102419/1000000)⟩, ⟨268, false, (64909/200000)⟩, ⟨246, false, (139259/500000)⟩, ⟨46, false, (11929/62500)⟩, ⟨69, true, (245251/1000000)⟩, ⟨67, true, (2209/15625)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [19, 52, 53, 33, 9, 22, 68], ⟨17, true, (91133/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [20, 53, 54, 34, 5, 37, 47], ⟨247, false, (107989/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [21, 54, 55, 35, 5, 46], ⟨278, false, (146857/250000)⟩⟩, ⟨.polynomial 0, [74, 28, 15], ⟨45, true, (491413/1000000)⟩⟩, ⟨.polynomial 111, [11, 31, 37], ⟨78, true, (55179/125000)⟩⟩, ⟨.polynomial 98, [32, 11, 21], ⟨89, true, (731307/1000000)⟩⟩, ⟨.polynomial 99, [32, 19, 40], ⟨247, true, (204227/500000)⟩⟩, ⟨.polynomial 3, [33, 38, 24], ⟨249, true, (142091/200000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (142091/200000)⟩, ⟨247, true, (204227/500000)⟩, ⟨89, true, (731307/1000000)⟩, ⟨78, true, (55179/125000)⟩, ⟨45, true, (491413/1000000)⟩, ⟨278, false, (146857/250000)⟩, ⟨247, false, (107989/200000)⟩, ⟨17, true, (91133/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 100, [21, 38, 41], ⟨278, true, (9319/20000)⟩⟩, ⟨.polynomial 100, [6, 22, 39], ⟨678, false, (34179/125000)⟩⟩, ⟨.polynomial 112, [40, 41, 26], ⟨289, true, (75387/100000)⟩⟩, ⟨.polynomial 101, [55, 2, 63], ⟨279, false, (12681/40000)⟩⟩, ⟨.polynomial 4, [35, 73, 22], ⟨349, true, (469243/1000000)⟩⟩, ⟨.polynomial 72, [75, 21, 67], ⟨138, true, (337399/1000000)⟩⟩, ⟨.polynomial 74, [25, 72, 71], ⟨145, true, (319347/1000000)⟩⟩, ⟨.polynomial 6, [91, 4, 58, 82, 62], ⟨28, true, (107589/1000000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (107589/1000000)⟩, ⟨145, true, (319347/1000000)⟩, ⟨138, true, (337399/1000000)⟩, ⟨349, true, (469243/1000000)⟩, ⟨279, false, (12681/40000)⟩, ⟨289, true, (75387/100000)⟩, ⟨678, false, (34179/125000)⟩, ⟨278, true, (9319/20000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨28, true, (107589/1000000)⟩, ⟨145, true, (319347/1000000)⟩, ⟨138, true, (337399/1000000)⟩, ⟨349, true, (469243/1000000)⟩, ⟨279, false, (12681/40000)⟩, ⟨289, true, (75387/100000)⟩, ⟨678, false, (34179/125000)⟩, ⟨278, true, (9319/20000)⟩, ⟨249, true, (142091/200000)⟩, ⟨247, true, (204227/500000)⟩, ⟨89, true, (731307/1000000)⟩, ⟨78, true, (55179/125000)⟩, ⟨45, true, (491413/1000000)⟩, ⟨278, false, (146857/250000)⟩, ⟨247, false, (107989/200000)⟩, ⟨17, true, (91133/500000)⟩, ⟨47, false, (490417/1000000)⟩, ⟨27, true, (24581/200000)⟩, ⟨26, true, (102419/1000000)⟩, ⟨67, true, (2209/15625)⟩, ⟨479, true, (26791/250000)⟩, ⟨456, true, (119809/500000)⟩, ⟨267, true, (27889/250000)⟩, ⟨134, false, (683671/1000000)⟩, ⟨689, true, (168977/500000)⟩, ⟨346, true, (2861/15625)⟩, ⟨345, true, (145573/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (91791/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 28, 29, 31, 32, 40, 51, 56, 57, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 79, 80, 81, 82, 85, 86, 87, 88, 90, 91] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 79, [26, 2, 44, 43, 23], ⟨358, true, (83123/500000)⟩⟩, ⟨.polynomial 9, [51, 43, 13, 45, 28], ⟨48, true, (48037/200000)⟩⟩, ⟨.polynomial 11, [47, 44, 46, 3, 29], ⟨148, true, (115719/500000)⟩⟩, ⟨.polynomial 113, [28, 45, 47, 24, 30], ⟨468, true, (64237/500000)⟩⟩, ⟨.polynomial 81, [48, 45, 7, 46, 31], ⟨489, true, (170877/1000000)⟩⟩, ⟨.polynomial 83, [4, 46, 33, 47, 32], ⟨589, true, (81057/500000)⟩⟩, ⟨.polynomial 114, [25, 42, 17, 43, 12], ⟨79, true, (7929/40000)⟩⟩, ⟨.polynomial 104, [16, 44, 29, 27, 11], ⟨467, true, (15753/100000)⟩⟩]
def state33 : List Endpoint := [⟨467, true, (15753/100000)⟩, ⟨79, true, (7929/40000)⟩, ⟨589, true, (81057/500000)⟩, ⟨489, true, (170877/1000000)⟩, ⟨468, true, (64237/500000)⟩, ⟨148, true, (115719/500000)⟩, ⟨48, true, (48037/200000)⟩, ⟨358, true, (83123/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 105, [30, 44, 15, 45, 14], ⟨279, true, (196421/1000000)⟩⟩, ⟨.polynomial 105, [31, 45, 16, 46, 13], ⟨678, true, (42353/250000)⟩⟩, ⟨.polynomial 115, [18, 46, 1, 5, 40], ⟨479, true, (113743/1000000)⟩⟩, ⟨.polynomial 106, [33, 59, 48, 63, 2, 60, 27], ⟨269, true, (5647/25000)⟩⟩, ⟨.polynomial 23, [36, 64, 17, 61, 0, 10, 47], ⟨268, true, (213897/1000000)⟩⟩, ⟨.polynomial 107, [37, 25, 7, 62, 52, 11, 48], ⟨568, true, (296223/1000000)⟩⟩, ⟨.polynomial 116, [63, 21, 10, 31, 12, 36, 28], ⟨68, true, (79561/500000)⟩⟩, ⟨.polynomial 117, [0, 6, 39, 32, 25, 37, 28], ⟨69, true, (131397/500000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (131397/500000)⟩, ⟨68, true, (79561/500000)⟩, ⟨568, true, (296223/1000000)⟩, ⟨268, true, (213897/1000000)⟩, ⟨269, true, (5647/25000)⟩, ⟨479, true, (113743/1000000)⟩, ⟨678, true, (42353/250000)⟩, ⟨279, true, (196421/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [68, 40, 65, 21, 34, 11, 48], ⟨246, true, (162807/1000000)⟩⟩, ⟨.polynomial 41, [68, 41, 63, 27, 35, 11, 47], ⟨56, true, (165283/1000000)⟩⟩, ⟨.polynomial 43, [67, 0, 39], ⟨45, true, (497901/1000000)⟩⟩, ⟨.polynomial 48, [38, 4, 9], ⟨78, true, (46991/100000)⟩⟩, ⟨.polynomial 118, [0, 13, 56], ⟨89, true, (152227/200000)⟩⟩, ⟨.polynomial 50, [4, 43, 13], ⟨247, true, (431893/1000000)⟩⟩, ⟨.polynomial 119, [0, 13, 11], ⟨249, true, (742057/1000000)⟩⟩, ⟨.polynomial 120, [45, 10, 13], ⟨278, true, (98973/200000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (98973/200000)⟩, ⟨249, true, (742057/1000000)⟩, ⟨247, true, (431893/1000000)⟩, ⟨89, true, (152227/200000)⟩, ⟨78, true, (46991/100000)⟩, ⟨45, true, (497901/1000000)⟩, ⟨56, true, (165283/1000000)⟩, ⟨246, true, (162807/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨278, true, (98973/200000)⟩, ⟨249, true, (742057/1000000)⟩, ⟨89, true, (152227/200000)⟩, ⟨78, true, (46991/100000)⟩, ⟨45, true, (497901/1000000)⟩, ⟨56, true, (165283/1000000)⟩, ⟨246, true, (162807/1000000)⟩, ⟨69, true, (131397/500000)⟩, ⟨568, true, (296223/1000000)⟩, ⟨268, true, (213897/1000000)⟩, ⟨269, true, (5647/25000)⟩, ⟨479, true, (113743/1000000)⟩, ⟨678, true, (42353/250000)⟩, ⟨279, true, (196421/1000000)⟩, ⟨467, true, (15753/100000)⟩, ⟨79, true, (7929/40000)⟩, ⟨489, true, (170877/1000000)⟩, ⟨148, true, (115719/500000)⟩, ⟨48, true, (48037/200000)⟩, ⟨28, true, (107589/1000000)⟩, ⟨17, true, (91133/500000)⟩, ⟨27, true, (24581/200000)⟩, ⟨26, true, (102419/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨29, true, (53099/500000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨24, true, (324488819/2000000000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 39, 41, 42, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 70, 71, 73, 74, 76] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 94, [9, 10, 25], ⟨689, false, (218099/500000)⟩⟩, ⟨.polynomial 121, [14, 26, 32], ⟨278, false, (293277/500000)⟩⟩, ⟨.polynomial 121, [2, 15, 33], ⟨289, true, (392143/500000)⟩⟩, ⟨.polynomial 54, [17, 14, 35], ⟨469, true, (364273/1000000)⟩⟩, ⟨.polynomial 56, [16, 36, 35], ⟨689, true, (88853/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,8, false⟩, [35, 1, 12, 45, 23, 7], ⟨68, true, (159837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [35, 40, 26, 45, 24, 42, 23], ⟨478, true, (133837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [35, 40, 22, 46, 29, 45, 17], ⟨267, true, (22669/200000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (22669/200000)⟩, ⟨478, true, (133837/1000000)⟩, ⟨68, true, (159837/1000000)⟩, ⟨689, true, (88853/250000)⟩, ⟨469, true, (364273/1000000)⟩, ⟨289, true, (392143/500000)⟩, ⟨278, false, (293277/500000)⟩, ⟨689, false, (218099/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [35, 3, 15, 2, 12, 44, 43], ⟨456, true, (257481/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [35, 17, 18, 47, 30, 48, 12], ⟨67, true, (73211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [8, 22, 19, 2, 34, 25, 12], ⟨69, true, (66579/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,4, true⟩, [36, 6, 21, 20, 53, 29, 41], ⟨46, false, (9629/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,8, true⟩, [37, 7, 22, 21, 31, 39], ⟨68, false, (125337/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [38, 44, 26, 13, 14, 29], ⟨479, true, (58549/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [13, 45, 46, 26, 2, 32, 44], ⟨47, false, (231083/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [14, 46, 47, 27, 2, 42], ⟨78, false, (277643/500000)⟩⟩]
def state37 : List Endpoint := [⟨78, false, (277643/500000)⟩, ⟨47, false, (231083/500000)⟩, ⟨479, true, (58549/500000)⟩, ⟨68, false, (125337/500000)⟩, ⟨46, false, (9629/62500)⟩, ⟨69, true, (66579/250000)⟩, ⟨67, true, (73211/500000)⟩, ⟨456, true, (257481/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [15, 47, 48, 28, 5, 18], ⟨79, true, (109529/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [16, 48, 49, 29, 27, 14], ⟨279, true, (215373/1000000)⟩⟩, ⟨.polynomial 0, [58, 23, 9], ⟨45, true, (128941/250000)⟩⟩, ⟨.polynomial 63, [59, 9, 33], ⟨47, true, (49619/125000)⟩⟩, ⟨.polynomial 63, [5, 60, 10], ⟨467, false, (27843/125000)⟩⟩, ⟨.polynomial 122, [1, 4, 7], ⟨49, true, (183277/250000)⟩⟩, ⟨.polynomial 99, [28, 14, 36], ⟨247, true, (216841/500000)⟩⟩, ⟨.polynomial 100, [15, 32, 35], ⟨278, true, (248327/500000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (248327/500000)⟩, ⟨247, true, (216841/500000)⟩, ⟨49, true, (183277/250000)⟩, ⟨467, false, (27843/125000)⟩, ⟨47, true, (49619/125000)⟩, ⟨45, true, (128941/250000)⟩, ⟨279, true, (215373/1000000)⟩, ⟨79, true, (109529/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨278, true, (248327/500000)⟩, ⟨247, true, (216841/500000)⟩, ⟨49, true, (183277/250000)⟩, ⟨467, false, (27843/125000)⟩, ⟨47, true, (49619/125000)⟩, ⟨45, true, (128941/250000)⟩, ⟨279, true, (215373/1000000)⟩, ⟨78, false, (277643/500000)⟩, ⟨47, false, (231083/500000)⟩, ⟨479, true, (58549/500000)⟩, ⟨67, true, (73211/500000)⟩, ⟨267, true, (22669/200000)⟩, ⟨478, true, (133837/1000000)⟩, ⟨689, true, (88853/250000)⟩, ⟨345, false, (153/500)⟩, ⟨289, false, (35039/40000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨24, true, (324488819/2000000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 16, 17, 19, 47, 49, 54, 55, 56, 60, 61, 64, 65, 66] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 101, [0, 6, 17], ⟨289, true, (805027/1000000)⟩⟩, ⟨.polynomial 101, [16, 1, 18], ⟨279, false, (286321/1000000)⟩⟩, ⟨.polynomial 9, [24, 21, 7, 22, 16], ⟨48, true, (123793/500000)⟩⟩, ⟨.polynomial 123, [7, 21, 13, 12, 6], ⟨79, true, (24271/100000)⟩⟩, ⟨.polynomial 124, [8, 21, 0, 16, 11], ⟨479, true, (6249/50000)⟩⟩, ⟨.polynomial 104, [6, 23, 16, 0, 8], ⟨279, true, (244667/1000000)⟩⟩, ⟨.polynomial 105, [17, 23, 6, 24, 4], ⟨678, true, (198133/1000000)⟩⟩, ⟨.polynomial 106, [18, 9, 25, 30, 1, 28, 15], ⟨269, true, (130837/500000)⟩⟩]
def state39 : List Endpoint := [⟨269, true, (130837/500000)⟩, ⟨678, true, (198133/1000000)⟩, ⟨279, true, (244667/1000000)⟩, ⟨479, true, (6249/50000)⟩, ⟨79, true, (24271/100000)⟩, ⟨48, true, (123793/500000)⟩, ⟨279, false, (286321/1000000)⟩, ⟨289, true, (805027/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [21, 31, 7, 29, 0, 5, 24], ⟨268, true, (235531/1000000)⟩⟩, ⟨.polynomial 120, [20, 0, 2], ⟨278, true, (547009/1000000)⟩⟩, ⟨.polynomial 121, [4, 25, 27], ⟨278, false, (134577/250000)⟩⟩]
def state40 : List Endpoint := [⟨278, false, (134577/250000)⟩, ⟨278, true, (547009/1000000)⟩, ⟨268, true, (235531/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  exact false_of_endpoints (index := areaIndex (2,7,8))
    (l := 1) (u := 0) (low := (547009/1000000)) (high := (134577/250000))
    hstate40 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmppmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmpp
