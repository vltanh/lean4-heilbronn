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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmpm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9950558372041/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-76368236393/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1482988377089/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1138289689/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19971677/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1687945136247/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-621369732267/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1624485202149/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((387005062047/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((5170718743049/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (43513710777/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨125, false, (26169394443/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (85385581097363/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (4926874501581/31375000000000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84121640713049/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (118187403119/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43513710777/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43513710777/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52126562111/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52126562111/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (263758018003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((263758018003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141211561/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141211561/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (171934635699491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((171934635699491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52765631203/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52765631203/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26169394443/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26169394443/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10573857937/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10573857937/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (85385581097363/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((85385581097363/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (4926874501581/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-4926874501581/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109788439/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109788439/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84121640713049/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84121640713049/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (118187403119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-118187403119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(-1,[239, 479]), (-1,[249, 379]), (1,[279, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [[(-1,[14, 489]), (-1,[48, 149]), (1,[49, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.2
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 45, 36], ⟨349, true, (343031/1000000)⟩⟩, ⟨.polynomial 1, [9, 52, 35], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [94, 82, 91, 89, 29], ⟨13, true, (55269/500000)⟩⟩, ⟨.polynomial 3, [94, 65, 92, 69, 18], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [76, 70, 75, 71, 15], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [73, 68, 71, 69, 21], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [98, 60, 3, 80, 31], ⟨123, true, (54411/500000)⟩⟩, ⟨.polynomial 7, [65, 57, 62, 61, 17], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨123, true, (54411/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (55269/500000)⟩, ⟨357, false, (100899/200000)⟩, ⟨349, true, (343031/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 57, 7, 58, 18], ⟨389, true, (69397/500000)⟩⟩, ⟨.polynomial 9, [63, 56, 62, 61, 15], ⟨356, true, (132101/1000000)⟩⟩, ⟨.polynomial 10, [5, 45, 76, 65, 19], ⟨248, true, (28241/250000)⟩⟩, ⟨.polynomial 11, [98, 55, 91, 69, 19], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 12, [99, 46, 91, 66, 34], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 13, [102, 67, 93, 6, 26], ⟨13, true, (28559/250000)⟩⟩, ⟨.polynomial 14, [99, 48, 93, 65, 12], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [11, 54, 92, 81, 38], ⟨129, true, (55617/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (55617/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨13, true, (28559/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨248, true, (28241/250000)⟩, ⟨356, true, (132101/1000000)⟩, ⟨389, true, (69397/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 44, 75, 52, 19], ⟨279, true, (25973/200000)⟩⟩, ⟨.polynomial 17, [45, 5, 52, 96, 53, 95, 37], ⟨478, true, (53963/500000)⟩⟩, ⟨.polynomial 18, [76, 3, 62, 103, 75, 97, 26], ⟨47, true, (74857/500000)⟩⟩, ⟨.polynomial 19, [71, 82, 66, 84, 68, 83, 37], ⟨169, true, (11031/100000)⟩⟩, ⟨.polynomial 20, [74, 108, 100, 93, 6, 84, 45], ⟨126, true, (721/6250)⟩⟩, ⟨.polynomial 21, [9, 71, 63, 7, 102, 75, 31], ⟨58, true, (74803/250000)⟩⟩, ⟨.polynomial 22, [11, 69, 57, 95, 88, 70, 33], ⟨346, true, (4609/40000)⟩⟩, ⟨.polynomial 23, [103, 68, 57, 106, 102, 72, 30], ⟨17, true, (6461/62500)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (6461/62500)⟩, ⟨346, true, (4609/40000)⟩, ⟨58, true, (74803/250000)⟩, ⟨126, true, (721/6250)⟩, ⟨169, true, (11031/100000)⟩, ⟨47, true, (74857/500000)⟩, ⟨478, true, (53963/500000)⟩, ⟨279, true, (25973/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 71, 88, 23, 92, 77, 41], ⟨456, true, (27821/250000)⟩⟩, ⟨.polynomial 25, [115, 64, 105, 91, 114, 66, 38], ⟨49, true, (150903/500000)⟩⟩, ⟨.polynomial 26, [105, 61, 101, 67, 4, 62, 49], ⟨578, true, (47499/500000)⟩⟩, ⟨.polynomial 27, [73, 60, 55, 81, 18, 61, 29], ⟨379, true, (5203/50000)⟩⟩, ⟨.polynomial 28, [119, 60, 2, 92, 24, 3, 42], ⟨56, true, (6697/50000)⟩⟩, ⟨.polynomial 29, [120, 60, 95, 108, 25, 72, 52], ⟨257, true, (119271/1000000)⟩⟩, ⟨.polynomial 30, [88, 60, 74, 78, 84, 68, 40], ⟨568, true, (14543/125000)⟩⟩, ⟨.polynomial 31, [100, 59, 70, 91, 15, 13, 45], ⟨178, true, (152667/1000000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (152667/1000000)⟩, ⟨568, true, (14543/125000)⟩, ⟨257, true, (119271/1000000)⟩, ⟨56, true, (6697/50000)⟩, ⟨379, true, (5203/50000)⟩, ⟨578, true, (47499/500000)⟩, ⟨49, true, (150903/500000)⟩, ⟨456, true, (27821/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨178, true, (152667/1000000)⟩, ⟨568, true, (14543/125000)⟩, ⟨257, true, (119271/1000000)⟩, ⟨56, true, (6697/50000)⟩, ⟨379, true, (5203/50000)⟩, ⟨578, true, (47499/500000)⟩, ⟨456, true, (27821/250000)⟩, ⟨17, true, (6461/62500)⟩, ⟨346, true, (4609/40000)⟩, ⟨126, true, (721/6250)⟩, ⟨169, true, (11031/100000)⟩, ⟨47, true, (74857/500000)⟩, ⟨478, true, (53963/500000)⟩, ⟨279, true, (25973/200000)⟩, ⟨129, true, (55617/500000)⟩, ⟨13, true, (28559/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨248, true, (28241/250000)⟩, ⟨356, true, (132101/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (118187403119/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 79, 82, 83, 84, 86, 87, 89, 90, 92, 93, 96, 98, 100, 101, 104, 105, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [86, 48, 80, 4, 15, 50, 30], ⟨79, true, (20289/200000)⟩⟩, ⟨.polynomial 33, [66, 48, 63, 51, 21, 49, 25], ⟨379, true, (61031/500000)⟩⟩, ⟨.polynomial 34, [87, 84, 10], ⟨34, true, (12049/40000)⟩⟩, ⟨.polynomial 35, [14, 2, 56], ⟨49, true, (344159/1000000)⟩⟩, ⟨.polynomial 36, [83, 11, 56], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 37, [8, 82, 6], ⟨58, true, (85821/250000)⟩⟩, ⟨.polynomial 38, [85, 5, 56], ⟨59, true, (57489/200000)⟩⟩, ⟨.polynomial 39, [83, 78, 26], ⟨235, true, (318101/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (318101/1000000)⟩, ⟨59, true, (57489/200000)⟩, ⟨58, true, (85821/250000)⟩, ⟨15, true, (9043/31250)⟩, ⟨49, true, (344159/1000000)⟩, ⟨34, true, (12049/40000)⟩, ⟨379, true, (61031/500000)⟩, ⟨79, true, (20289/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 79, 14], ⟨245, true, (74321/250000)⟩⟩, ⟨.polynomial 41, [43, 22, 62], ⟨247, false, (65363/100000)⟩⟩, ⟨.polynomial 42, [12, 23, 60], ⟨259, true, (42767/125000)⟩⟩, ⟨.polynomial 43, [41, 30, 75], ⟨156, false, (325697/500000)⟩⟩, ⟨.polynomial 44, [28, 10, 62], ⟨359, true, (387491/1000000)⟩⟩, ⟨.polynomial 45, [77, 74, 23], ⟨139, true, (29631/100000)⟩⟩, ⟨.polynomial 46, [26, 67, 61], ⟨489, true, (146963/500000)⟩⟩, ⟨.polynomial 47, [67, 20, 15], ⟨158, true, (68133/200000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (68133/200000)⟩, ⟨489, true, (146963/500000)⟩, ⟨139, true, (29631/100000)⟩, ⟨359, true, (387491/1000000)⟩, ⟨156, false, (325697/500000)⟩, ⟨259, true, (42767/125000)⟩, ⟨247, false, (65363/100000)⟩, ⟨245, true, (74321/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 66, 63], ⟨589, true, (140499/500000)⟩⟩, ⟨.polynomial 49, [106, 7], ⟨27, true, (100737/1000000)⟩⟩, ⟨.polynomial 50, [13, 6], ⟨16, true, (26279/250000)⟩⟩, ⟨.polynomial 51, [12, 42], ⟨69, true, (4867/40000)⟩⟩, ⟨.polynomial 52, [74, 46], ⟨146, true, (135131/1000000)⟩⟩, ⟨.polynomial 53, [16], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 54, [82], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 55, [88], ⟨345, false, (153/500)⟩⟩]
def state6 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (135131/1000000)⟩, ⟨69, true, (4867/40000)⟩, ⟨16, true, (26279/250000)⟩, ⟨27, true, (100737/1000000)⟩, ⟨589, true, (140499/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 32, 106, 109, 103, 40, 83], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [71, 33, 107, 110, 32, 88, 81], ⟨167, true, (5769/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [72, 34, 108, 111, 104, 12, 81], ⟨169, true, (27363/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 88, 7, 112, 108, 93, 12], ⟨468, true, (17037/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [72, 89, 8, 113, 22, 48, 11], ⟨568, true, (19691/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [71, 81, 36, 108, 70, 68], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 82, 37, 109, 27, 98, 97], ⟨347, true, (9639/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [73, 83, 38, 110, 114, 51, 93], ⟨378, true, (61167/500000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (61167/500000)⟩, ⟨347, true, (9639/50000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨568, true, (19691/125000)⟩, ⟨468, true, (17037/125000)⟩, ⟨169, true, (27363/200000)⟩, ⟨167, true, (5769/50000)⟩, ⟨567, true, (101939/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [74, 84, 39, 111, 26, 16], ⟨578, true, (12047/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 4, 110, 36, 123, 25, 108], ⟨236, true, (29221/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 84, 33, 113, 123, 25, 106], ⟨247, true, (5317/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 85, 34, 114, 122, 106, 56], ⟨267, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [76, 86, 35, 115, 117, 94, 21], ⟨478, true, (73761/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 86, 114, 18, 54, 97, 95], ⟨456, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [76, 57, 109, 4, 20, 122, 117], ⟨67, true, (117329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [76, 100, 60, 5, 108, 7, 86], ⟨678, true, (121081/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (121081/1000000)⟩, ⟨67, true, (117329/1000000)⟩, ⟨456, true, (26033/200000)⟩, ⟨478, true, (73761/500000)⟩, ⟨267, true, (49187/500000)⟩, ⟨247, true, (5317/15625)⟩, ⟨236, true, (29221/250000)⟩, ⟨578, true, (12047/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (121081/1000000)⟩, ⟨67, true, (117329/1000000)⟩, ⟨456, true, (26033/200000)⟩, ⟨478, true, (73761/500000)⟩, ⟨267, true, (49187/500000)⟩, ⟨247, true, (5317/15625)⟩, ⟨236, true, (29221/250000)⟩, ⟨578, true, (12047/125000)⟩, ⟨347, true, (9639/50000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨468, true, (17037/125000)⟩, ⟨169, true, (27363/200000)⟩, ⟨167, true, (5769/50000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (135131/1000000)⟩, ⟨489, true, (146963/500000)⟩, ⟨139, true, (29631/100000)⟩, ⟨359, true, (387491/1000000)⟩, ⟨259, true, (42767/125000)⟩, ⟨245, true, (74321/250000)⟩, ⟨15, true, (9043/31250)⟩, ⟨49, true, (344159/1000000)⟩, ⟨34, true, (12049/40000)⟩, ⟨379, true, (61031/500000)⟩, ⟨346, true, (4609/40000)⟩, ⟨126, true, (721/6250)⟩, ⟨279, true, (25973/200000)⟩, ⟨129, true, (55617/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨248, true, (28241/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (118187403119/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 29, 31, 35, 36, 37, 38, 48, 49, 53, 54, 56, 58, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 122, 126, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 2, 77, 79, 78, 21], ⟨269, true, (139653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 18, 29, 80, 82, 74, 71], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [46, 60, 78, 30, 24, 70, 68], ⟨456, true, (136337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 61, 79, 31, 8, 67, 6], ⟨467, true, (3999/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [48, 62, 80, 32, 82, 67, 22], ⟨469, true, (327137/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [49, 63, 81, 33, 34, 62, 61], ⟨679, true, (97093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [21, 23, 77, 33, 95, 94, 93], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 66, 33, 38, 23, 30, 90], ⟨17, true, (149087/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (149087/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (97093/1000000)⟩, ⟨469, true, (327137/1000000)⟩, ⟨467, true, (3999/31250)⟩, ⟨456, true, (136337/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨269, true, (139653/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 19, 77, 79, 80, 28], ⟨356, true, (14683/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [48, 20, 78, 80, 50, 69], ⟨156, false, (625871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 71, 74, 77, 35, 96, 26], ⟨37, true, (20691/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [48, 68, 73, 75, 26, 50], ⟨137, false, (587543/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 24, 25, 73, 45, 82, 10], ⟨378, true, (27971/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 69, 72, 20, 85, 83, 32], ⟨137, true, (168647/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 70, 73, 21, 5, 12, 83], ⟨367, true, (20581/200000)⟩⟩, ⟨.polynomial 56, [19, 9], ⟨249, true, (702317/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (702317/1000000)⟩, ⟨367, true, (20581/200000)⟩, ⟨137, true, (168647/500000)⟩, ⟨378, true, (27971/200000)⟩, ⟨137, false, (587543/1000000)⟩, ⟨37, true, (20691/62500)⟩, ⟨156, false, (625871/1000000)⟩, ⟨356, true, (14683/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [1, 29], ⟨135, true, (355847/500000)⟩⟩, ⟨.polynomial 58, [10, 102, 96], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 59, [103, 100, 28], ⟨48, true, (40287/125000)⟩⟩, ⟨.polynomial 60, [103, 11, 80], ⟨15, true, (335087/1000000)⟩⟩, ⟨.polynomial 61, [21, 102, 20], ⟨78, true, (33141/100000)⟩⟩, ⟨.polynomial 62, [27, 20, 90], ⟨239, true, (349537/1000000)⟩⟩, ⟨.polynomial 63, [101, 99, 19], ⟨245, true, (322337/1000000)⟩⟩, ⟨.polynomial 0, [31, 49, 85], ⟨349, true, (203921/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (203921/500000)⟩, ⟨245, true, (322337/1000000)⟩, ⟨239, true, (349537/1000000)⟩, ⟨78, true, (33141/100000)⟩, ⟨15, true, (335087/1000000)⟩, ⟨48, true, (40287/125000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (355847/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [95, 22, 82], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 65, [96, 94, 36], ⟨139, true, (64563/200000)⟩⟩, ⟨.polynomial 66, [29, 88, 82], ⟨489, true, (166761/500000)⟩⟩, ⟨.polynomial 3, [9, 57, 114, 11, 73], ⟨29, true, (11297/100000)⟩⟩, ⟨.polynomial 4, [109, 12, 6, 60, 71], ⟨234, true, (119567/1000000)⟩⟩, ⟨.polynomial 67, [115, 100, 45, 20, 70], ⟨36, true, (26169/250000)⟩⟩, ⟨.polynomial 7, [105, 5, 103, 13, 45], ⟨358, true, (35743/250000)⟩⟩, ⟨.polynomial 68, [14, 16, 62, 102, 19], ⟨356, true, (75971/500000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (75971/500000)⟩, ⟨358, true, (35743/250000)⟩, ⟨36, true, (26169/250000)⟩, ⟨234, true, (119567/1000000)⟩, ⟨29, true, (11297/100000)⟩, ⟨489, true, (166761/500000)⟩, ⟨139, true, (64563/200000)⟩, ⟨138, true, (59747/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨356, true, (75971/500000)⟩, ⟨358, true, (35743/250000)⟩, ⟨36, true, (26169/250000)⟩, ⟨234, true, (119567/1000000)⟩, ⟨29, true, (11297/100000)⟩, ⟨489, true, (166761/500000)⟩, ⟨139, true, (64563/200000)⟩, ⟨138, true, (59747/200000)⟩, ⟨349, true, (203921/500000)⟩, ⟨245, true, (322337/1000000)⟩, ⟨239, true, (349537/1000000)⟩, ⟨78, true, (33141/100000)⟩, ⟨15, true, (335087/1000000)⟩, ⟨48, true, (40287/125000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (355847/500000)⟩, ⟨249, true, (702317/1000000)⟩, ⟨367, true, (20581/200000)⟩, ⟨137, true, (168647/500000)⟩, ⟨378, true, (27971/200000)⟩, ⟨37, true, (20691/62500)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (327137/1000000)⟩, ⟨467, true, (3999/31250)⟩, ⟨456, true, (136337/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨678, true, (121081/1000000)⟩, ⟨236, true, (29221/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨468, true, (17037/125000)⟩, ⟨169, true, (27363/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨359, true, (387491/1000000)⟩, ⟨49, true, (344159/1000000)⟩, ⟨379, true, (61031/500000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (118187403119/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 27, 28, 29, 30, 32, 38, 41, 42, 43, 46, 47, 48, 52, 56, 58, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [3, 68, 9, 73, 31], ⟨248, true, (4197/31250)⟩⟩, ⟨.polynomial 70, [79, 6, 0, 66, 48], ⟨148, true, (2783/12500)⟩⟩, ⟨.polynomial 11, [86, 72, 14, 77, 45], ⟨45, true, (107909/500000)⟩⟩, ⟨.polynomial 12, [87, 66, 85, 18, 56], ⟨357, true, (87461/500000)⟩⟩, ⟨.polynomial 71, [19, 72, 5, 74, 42], ⟨345, true, (64103/500000)⟩⟩, ⟨.polynomial 72, [38, 68, 17, 23, 48], ⟨17, true, (39913/250000)⟩⟩, ⟨.polynomial 15, [10, 71, 87, 22, 60], ⟨129, true, (115391/1000000)⟩⟩, ⟨.polynomial 73, [17, 71, 23, 43, 51], ⟨279, true, (71541/500000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (71541/500000)⟩, ⟨129, true, (115391/1000000)⟩, ⟨17, true, (39913/250000)⟩, ⟨345, true, (64103/500000)⟩, ⟨357, true, (87461/500000)⟩, ⟨45, true, (107909/500000)⟩, ⟨148, true, (2783/12500)⟩, ⟨248, true, (4197/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [3, 2, 78, 28, 82, 90, 51], ⟨47, true, (87571/500000)⟩⟩, ⟨.polynomial 20, [24, 30, 21, 36, 42, 85, 65], ⟨126, true, (170383/1000000)⟩⟩, ⟨.polynomial 74, [78, 37, 11, 87, 83, 86, 41], ⟨268, true, (2681/25000)⟩⟩, ⟨.polynomial 75, [8, 83, 35, 44, 94, 26, 43], ⟨56, true, (43589/250000)⟩⟩, ⟨.polynomial 21, [9, 19, 80, 45, 25, 27, 44], ⟨58, true, (222441/500000)⟩⟩, ⟨.polynomial 76, [96, 31, 36, 46, 4, 85, 45], ⟨67, true, (58729/500000)⟩⟩, ⟨.polynomial 77, [97, 20, 36, 47, 49, 86, 46], ⟨69, true, (13583/62500)⟩⟩, ⟨.polynomial 22, [14, 86, 20, 42, 31, 40, 60], ⟨346, true, (149059/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (149059/1000000)⟩, ⟨69, true, (13583/62500)⟩, ⟨67, true, (58729/500000)⟩, ⟨58, true, (222441/500000)⟩, ⟨56, true, (43589/250000)⟩, ⟨268, true, (2681/25000)⟩, ⟨126, true, (170383/1000000)⟩, ⟨47, true, (87571/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [25, 87, 92, 24, 93, 50, 66], ⟨456, true, (138041/1000000)⟩⟩, ⟨.polynomial 78, [32, 100, 29, 1, 50, 0, 73], ⟨146, true, (89037/500000)⟩⟩, ⟨.polynomial 26, [100, 23, 29, 85, 5, 82, 72], ⟨578, true, (7687/62500)⟩⟩, ⟨.polynomial 29, [33, 80, 35, 101, 23, 88, 73], ⟨257, true, (12393/100000)⟩⟩, ⟨.polynomial 30, [15, 80, 90, 45, 35, 49, 52], ⟨568, true, (97349/500000)⟩⟩, ⟨.polynomial 79, [19, 92, 28, 43, 94, 51, 53], ⟨689, true, (181909/1000000)⟩⟩, ⟨.polynomial 32, [106, 81, 34, 58, 55, 83, 65], ⟨79, true, (133569/1000000)⟩⟩, ⟨.polynomial 33, [38, 81, 30, 84, 24, 82, 61], ⟨379, true, (129643/1000000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (129643/1000000)⟩, ⟨79, true, (133569/1000000)⟩, ⟨689, true, (181909/1000000)⟩, ⟨568, true, (97349/500000)⟩, ⟨257, true, (12393/100000)⟩, ⟨578, true, (7687/62500)⟩, ⟨146, true, (89037/500000)⟩, ⟨456, true, (138041/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [26, 107, 8], ⟨34, true, (69347/200000)⟩⟩, ⟨.polynomial 35, [16, 2, 89], ⟨49, true, (401711/1000000)⟩⟩, ⟨.polynomial 36, [108, 20, 89], ⟨15, true, (86413/250000)⟩⟩, ⟨.polynomial 37, [15, 107, 6], ⟨58, true, (231027/500000)⟩⟩, ⟨.polynomial 80, [14, 108, 54], ⟨78, true, (331539/1000000)⟩⟩, ⟨.polynomial 81, [109, 14, 7], ⟨89, true, (492237/1000000)⟩⟩, ⟨.polynomial 39, [57, 106, 30], ⟨235, true, (180913/500000)⟩⟩, ⟨.polynomial 40, [108, 107, 14], ⟨245, true, (324041/1000000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (324041/1000000)⟩, ⟨235, true, (180913/500000)⟩, ⟨89, true, (492237/1000000)⟩, ⟨78, true, (331539/1000000)⟩, ⟨58, true, (231027/500000)⟩, ⟨15, true, (86413/250000)⟩, ⟨49, true, (401711/1000000)⟩, ⟨34, true, (69347/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨245, true, (324041/1000000)⟩, ⟨235, true, (180913/500000)⟩, ⟨89, true, (492237/1000000)⟩, ⟨78, true, (331539/1000000)⟩, ⟨58, true, (231027/500000)⟩, ⟨15, true, (86413/250000)⟩, ⟨49, true, (401711/1000000)⟩, ⟨34, true, (69347/200000)⟩, ⟨379, true, (129643/1000000)⟩, ⟨79, true, (133569/1000000)⟩, ⟨257, true, (12393/100000)⟩, ⟨578, true, (7687/62500)⟩, ⟨146, true, (89037/500000)⟩, ⟨456, true, (138041/1000000)⟩, ⟨346, true, (149059/1000000)⟩, ⟨69, true, (13583/62500)⟩, ⟨56, true, (43589/250000)⟩, ⟨268, true, (2681/25000)⟩, ⟨126, true, (170383/1000000)⟩, ⟨279, true, (71541/500000)⟩, ⟨129, true, (115391/1000000)⟩, ⟨17, true, (39913/250000)⟩, ⟨345, true, (64103/500000)⟩, ⟨357, true, (87461/500000)⟩, ⟨248, true, (4197/31250)⟩, ⟨358, true, (35743/250000)⟩, ⟨36, true, (26169/250000)⟩, ⟨489, true, (166761/500000)⟩, ⟨139, true, (64563/200000)⟩, ⟨138, true, (59747/200000)⟩, ⟨48, true, (40287/125000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (355847/500000)⟩, ⟨249, true, (702317/1000000)⟩, ⟨367, true, (20581/200000)⟩, ⟨137, true, (168647/500000)⟩, ⟨378, true, (27971/200000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 37, 38, 39, 45, 46, 47, 48, 49, 50, 51, 53, 60, 64, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [10, 19, 61], ⟨259, true, (90003/250000)⟩⟩, ⟨.polynomial 48, [12, 62, 59], ⟨589, true, (4828/15625)⟩⟩, ⟨.polynomial 53, [7], ⟨13, true, (86413/250000)⟩⟩, ⟨.polynomial 55, [25], ⟨135, false, (435897/500000)⟩⟩, ⟨.polynomial 55, [36], ⟨345, false, (144153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 19, 86, 31, 85, 28, 74], ⟨567, true, (102219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 20, 87, 32, 27, 41, 72], ⟨167, true, (132517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [64, 21, 88, 33, 86, 35, 72], ⟨169, true, (71213/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (71213/500000)⟩, ⟨167, true, (132517/1000000)⟩, ⟨567, true, (102219/1000000)⟩, ⟨345, false, (144153/500000)⟩, ⟨135, false, (435897/500000)⟩, ⟨13, true, (86413/250000)⟩, ⟨589, true, (4828/15625)⟩, ⟨259, true, (90003/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 79, 23, 34, 38, 81, 35], ⟨468, true, (148951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [64, 80, 24, 35, 13, 34, 7], ⟨568, true, (99793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [65, 81, 25, 36, 13, 46, 68], ⟨678, true, (16493/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 74, 32, 91, 48, 86, 29], ⟨267, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [65, 75, 33, 92, 9, 8], ⟨137, false, (577397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 3, 91, 29, 97, 14, 90], ⟨236, true, (121523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 75, 23, 94, 45, 14, 47], ⟨247, true, (1136/3125)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [66, 76, 24, 95, 45, 83, 42], ⟨478, true, (79601/500000)⟩⟩]
def state18 : List Endpoint := [⟨478, true, (79601/500000)⟩, ⟨247, true, (1136/3125)⟩, ⟨236, true, (121523/1000000)⟩, ⟨137, false, (577397/1000000)⟩, ⟨267, true, (26821/250000)⟩, ⟨678, true, (16493/125000)⟩, ⟨568, true, (99793/500000)⟩, ⟨468, true, (148951/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 29, 91, 92, 49, 15], ⟨269, true, (143183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 29, 35, 93, 94, 90, 46], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [65, 78, 35, 36, 18, 88, 86], ⟨456, true, (14247/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 79, 36, 37, 4, 85, 3], ⟨467, true, (68253/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 80, 37, 38, 53, 85, 47], ⟨469, true, (42137/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 81, 38, 39, 40, 80, 79], ⟨679, true, (98561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 34, 94, 36, 106, 53, 105], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 86, 58, 46, 20, 28], ⟨17, true, (42651/250000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (42651/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (98561/1000000)⟩, ⟨469, true, (42137/125000)⟩, ⟨467, true, (68253/500000)⟩, ⟨456, true, (14247/100000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (143183/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [20, 87, 59, 47, 19, 63], ⟨347, false, (476679/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 18, 59, 97, 57, 48], ⟨356, true, (155013/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [71, 18, 97, 98, 22, 88], ⟨156, false, (622447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 90, 93, 96, 34, 109, 24], ⟨37, true, (301/800)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [1, 21, 22, 91, 53, 57, 10], ⟨378, true, (151021/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 87, 90, 40, 61, 58, 57], ⟨137, true, (358627/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 88, 91, 41, 4, 12, 101], ⟨367, true, (104289/1000000)⟩⟩, ⟨.polynomial 82, [58, 74], ⟨148, true, (238399/1000000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (238399/1000000)⟩, ⟨367, true, (104289/1000000)⟩, ⟨137, true, (358627/1000000)⟩, ⟨378, true, (151021/1000000)⟩, ⟨37, true, (301/800)⟩, ⟨156, false, (622447/1000000)⟩, ⟨356, true, (155013/1000000)⟩, ⟨347, false, (476679/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨148, true, (238399/1000000)⟩, ⟨367, true, (104289/1000000)⟩, ⟨137, true, (358627/1000000)⟩, ⟨378, true, (151021/1000000)⟩, ⟨37, true, (301/800)⟩, ⟨347, false, (476679/1000000)⟩, ⟨17, true, (42651/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (98561/1000000)⟩, ⟨469, true, (42137/125000)⟩, ⟨467, true, (68253/500000)⟩, ⟨456, true, (14247/100000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (143183/1000000)⟩, ⟨478, true, (79601/500000)⟩, ⟨247, true, (1136/3125)⟩, ⟨236, true, (121523/1000000)⟩, ⟨137, false, (577397/1000000)⟩, ⟨267, true, (26821/250000)⟩, ⟨678, true, (16493/125000)⟩, ⟨468, true, (148951/1000000)⟩, ⟨169, true, (71213/500000)⟩, ⟨567, true, (102219/1000000)⟩, ⟨345, false, (144153/500000)⟩, ⟨135, false, (435897/500000)⟩, ⟨13, true, (86413/250000)⟩, ⟨89, true, (492237/1000000)⟩, ⟨49, true, (401711/1000000)⟩, ⟨379, true, (129643/1000000)⟩, ⟨129, true, (115391/1000000)⟩, ⟨345, true, (64103/500000)⟩, ⟨357, true, (87461/500000)⟩, ⟨248, true, (4197/31250)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 34, 38, 40, 52, 54, 55, 56, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 83, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [18, 8], ⟨249, true, (142539/200000)⟩⟩, ⟨.polynomial 57, [2, 23], ⟨135, true, (356679/500000)⟩⟩, ⟨.polynomial 58, [9, 72, 67], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 59, [73, 70, 23], ⟨48, true, (334951/1000000)⟩⟩, ⟨.polynomial 60, [73, 10, 56], ⟨15, true, (89151/250000)⟩⟩, ⟨.polynomial 83, [21, 23, 6], ⟨237, true, (41637/125000)⟩⟩, ⟨.polynomial 62, [22, 19, 66], ⟨239, true, (178853/500000)⟩⟩, ⟨.polynomial 63, [72, 71, 18], ⟨245, true, (32847/100000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (32847/100000)⟩, ⟨239, true, (178853/500000)⟩, ⟨237, true, (41637/125000)⟩, ⟨15, true, (89151/250000)⟩, ⟨48, true, (334951/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (356679/500000)⟩, ⟨249, true, (142539/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [69, 20, 57], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 65, [70, 69, 30], ⟨139, true, (164213/500000)⟩⟩, ⟨.polynomial 66, [24, 63, 58], ⟨489, true, (172601/500000)⟩⟩, ⟨.polynomial 3, [8, 40, 83, 10, 53], ⟨29, true, (28979/250000)⟩⟩, ⟨.polynomial 4, [78, 11, 5, 44, 51], ⟨234, true, (13043/100000)⟩⟩, ⟨.polynomial 84, [60, 47, 38, 43, 11], ⟨34, false, (823763/1000000)⟩⟩, ⟨.polynomial 85, [39, 15, 18, 75, 31], ⟨36, true, (123033/1000000)⟩⟩, ⟨.polynomial 7, [45, 6, 77, 13, 49], ⟨358, true, (72753/500000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (72753/500000)⟩, ⟨36, true, (123033/1000000)⟩, ⟨34, false, (823763/1000000)⟩, ⟨234, true, (13043/100000)⟩, ⟨29, true, (28979/250000)⟩, ⟨489, true, (172601/500000)⟩, ⟨139, true, (164213/500000)⟩, ⟨138, true, (300829/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [14, 17, 47, 77, 33], ⟨356, true, (7851/50000)⟩⟩, ⟨.polynomial 69, [4, 74, 9, 79, 40], ⟨248, true, (148029/1000000)⟩⟩, ⟨.polynomial 12, [89, 70, 87, 16, 62], ⟨357, true, (43789/250000)⟩⟩, ⟨.polynomial 71, [17, 76, 3, 78, 55], ⟨345, true, (129247/1000000)⟩⟩, ⟨.polynomial 72, [45, 72, 15, 22, 44], ⟨17, true, (183567/1000000)⟩⟩, ⟨.polynomial 86, [15, 74, 36, 49, 26], ⟨279, true, (163853/1000000)⟩⟩, ⟨.polynomial 87, [24, 75, 50, 77, 27], ⟨179, true, (95261/1000000)⟩⟩, ⟨.polynomial 15, [11, 77, 91, 22, 68], ⟨129, true, (1469/12500)⟩⟩]
def state23 : List Endpoint := [⟨129, true, (1469/12500)⟩, ⟨179, true, (95261/1000000)⟩, ⟨279, true, (163853/1000000)⟩, ⟨17, true, (183567/1000000)⟩, ⟨345, true, (129247/1000000)⟩, ⟨357, true, (43789/250000)⟩, ⟨248, true, (148029/1000000)⟩, ⟨356, true, (7851/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 18, [4, 3, 83, 28, 87, 93, 48], ⟨47, true, (97143/500000)⟩⟩, ⟨.polynomial 20, [23, 32, 20, 41, 50, 89, 72], ⟨126, true, (45963/250000)⟩⟩, ⟨.polynomial 74, [83, 42, 10, 91, 88, 90, 49], ⟨268, true, (23227/200000)⟩⟩, ⟨.polynomial 76, [97, 29, 37, 52, 2, 88, 61], ⟨67, true, (3419/25000)⟩⟩, ⟨.polynomial 77, [98, 18, 37, 53, 55, 89, 62], ⟨69, true, (31973/125000)⟩⟩, ⟨.polynomial 22, [11, 89, 18, 45, 28, 41, 68], ⟨346, true, (156937/1000000)⟩⟩, ⟨.polynomial 78, [28, 100, 25, 0, 55, 41, 77], ⟨146, true, (48931/250000)⟩⟩, ⟨.polynomial 29, [28, 81, 30, 100, 19, 89, 76], ⟨257, true, (125749/1000000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (125749/1000000)⟩, ⟨146, true, (48931/250000)⟩, ⟨346, true, (156937/1000000)⟩, ⟨69, true, (31973/125000)⟩, ⟨67, true, (3419/25000)⟩, ⟨268, true, (23227/200000)⟩, ⟨126, true, (45963/250000)⟩, ⟨47, true, (97143/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [28, 82, 21, 101, 58, 90, 77], ⟨578, true, (64963/500000)⟩⟩, ⟨.polynomial 79, [33, 93, 24, 42, 95, 54, 67], ⟨689, true, (189771/1000000)⟩⟩, ⟨.polynomial 32, [105, 11, 29, 62, 59, 84, 58], ⟨79, true, (7389/50000)⟩⟩, ⟨.polynomial 33, [33, 83, 26, 85, 19, 12, 71], ⟨379, true, (32687/250000)⟩⟩, ⟨.polynomial 34, [21, 106, 6], ⟨34, true, (37297/100000)⟩⟩, ⟨.polynomial 35, [12, 2, 90], ⟨49, true, (217533/500000)⟩⟩, ⟨.polynomial 36, [107, 17, 90], ⟨15, true, (369567/1000000)⟩⟩, ⟨.polynomial 80, [11, 106, 58], ⟨78, true, (45213/125000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (45213/125000)⟩, ⟨15, true, (369567/1000000)⟩, ⟨49, true, (217533/500000)⟩, ⟨34, true, (37297/100000)⟩, ⟨379, true, (32687/250000)⟩, ⟨79, true, (7389/50000)⟩, ⟨689, true, (189771/1000000)⟩, ⟨578, true, (64963/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨78, true, (45213/125000)⟩, ⟨15, true, (369567/1000000)⟩, ⟨49, true, (217533/500000)⟩, ⟨34, true, (37297/100000)⟩, ⟨379, true, (32687/250000)⟩, ⟨79, true, (7389/50000)⟩, ⟨689, true, (189771/1000000)⟩, ⟨578, true, (64963/500000)⟩, ⟨257, true, (125749/1000000)⟩, ⟨146, true, (48931/250000)⟩, ⟨346, true, (156937/1000000)⟩, ⟨69, true, (31973/125000)⟩, ⟨67, true, (3419/25000)⟩, ⟨268, true, (23227/200000)⟩, ⟨126, true, (45963/250000)⟩, ⟨129, true, (1469/12500)⟩, ⟨179, true, (95261/1000000)⟩, ⟨279, true, (163853/1000000)⟩, ⟨17, true, (183567/1000000)⟩, ⟨345, true, (129247/1000000)⟩, ⟨357, true, (43789/250000)⟩, ⟨248, true, (148029/1000000)⟩, ⟨356, true, (7851/50000)⟩, ⟨358, true, (72753/500000)⟩, ⟨36, true, (123033/1000000)⟩, ⟨34, false, (823763/1000000)⟩, ⟨489, true, (172601/500000)⟩, ⟨139, true, (164213/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨245, true, (32847/100000)⟩, ⟨237, true, (41637/125000)⟩, ⟨48, true, (334951/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (356679/500000)⟩, ⟨249, true, (142539/200000)⟩, ⟨367, true, (104289/1000000)⟩, ⟨137, true, (358627/1000000)⟩, ⟨378, true, (151021/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (42137/125000)⟩, ⟨456, true, (14247/100000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 34, 36, 37, 38, 39, 41, 42, 43, 47, 49, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 81, [73, 11, 6], ⟨89, true, (107711/200000)⟩⟩, ⟨.polynomial 41, [50, 18, 62], ⟨247, false, (309821/500000)⟩⟩, ⟨.polynomial 42, [10, 19, 60], ⟨259, true, (191301/500000)⟩⟩, ⟨.polynomial 89, [13, 71, 12], ⟨134, true, (445661/1000000)⟩⟩, ⟨.polynomial 90, [66, 65, 20], ⟨149, true, (281261/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨13, true, (369567/1000000)⟩⟩, ⟨.polynomial 54, [2], ⟨145, false, (554339/1000000)⟩⟩, ⟨.polynomial 55, [26], ⟨135, false, (870753/1000000)⟩⟩]
def state26 : List Endpoint := [⟨135, false, (870753/1000000)⟩, ⟨145, false, (554339/1000000)⟩, ⟨13, true, (369567/1000000)⟩, ⟨149, true, (281261/1000000)⟩, ⟨134, true, (445661/1000000)⟩, ⟨259, true, (191301/500000)⟩, ⟨247, false, (309821/500000)⟩, ⟨89, true, (107711/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [41], ⟨345, false, (143321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 19, 85, 33, 10, 42, 75], ⟨156, true, (345291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [35, 20, 86, 34, 85, 30, 75], ⟨567, true, (4091/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [36, 21, 87, 35, 29, 47, 73], ⟨167, true, (70121/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [37, 22, 88, 36, 86, 39, 7], ⟨169, true, (9231/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [67, 80, 24, 37, 44, 82, 39], ⟨468, true, (4919/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 81, 25, 38, 14, 51, 70], ⟨678, true, (35231/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 75, 33, 90, 53, 85, 29], ⟨267, true, (54809/500000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (54809/500000)⟩, ⟨678, true, (35231/250000)⟩, ⟨468, true, (4919/31250)⟩, ⟨169, true, (9231/62500)⟩, ⟨167, true, (70121/500000)⟩, ⟨567, true, (4091/40000)⟩, ⟨156, true, (345291/1000000)⟩, ⟨345, false, (143321/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 76, 34, 91, 10, 8], ⟨137, false, (573279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [68, 75, 22, 92, 49, 46, 51], ⟨247, true, (368393/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 76, 23, 93, 94, 58, 57], ⟨467, true, (17309/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [70, 77, 24, 94, 50, 83, 45], ⟨478, true, (162631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [61, 5, 93, 32, 99, 50, 92], ⟨236, true, (24671/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 30, 35, 92, 93, 90, 49], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 3, 6, 93, 56, 39], ⟨269, true, (150671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [72, 84, 40, 5, 72], ⟨279, false, (207551/500000)⟩⟩]
def state28 : List Endpoint := [⟨279, false, (207551/500000)⟩, ⟨269, true, (150671/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (24671/200000)⟩, ⟨478, true, (162631/1000000)⟩, ⟨467, true, (17309/125000)⟩, ⟨247, true, (368393/1000000)⟩, ⟨137, false, (573279/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [72, 81, 37, 38, 53, 90, 88], ⟨456, true, (144937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [73, 82, 38, 39, 7, 87, 5], ⟨467, true, (8679/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 83, 39, 40, 60, 21, 52], ⟨469, true, (343203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [75, 84, 40, 41, 44, 43, 83], ⟨679, true, (101181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [70, 37, 96, 38, 107, 60, 106], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [21, 19, 97, 51, 21], ⟨156, false, (620733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [22, 90, 66, 50, 24, 31], ⟨17, true, (599/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [23, 91, 67, 51, 22, 73], ⟨347, false, (465101/1000000)⟩⟩]
def state29 : List Endpoint := [⟨347, false, (465101/1000000)⟩, ⟨17, true, (599/3125)⟩, ⟨156, false, (620733/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (101181/1000000)⟩, ⟨469, true, (343203/1000000)⟩, ⟨467, true, (8679/62500)⟩, ⟨456, true, (144937/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [15, 20, 67, 100, 65, 52], ⟨356, true, (79093/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 93, 95, 98, 36, 110, 27], ⟨37, true, (198499/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 22, 23, 94, 57, 62, 12], ⟨378, true, (152541/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 91, 93, 42, 68, 63, 62], ⟨137, true, (361567/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [79, 92, 94, 43, 3, 14, 103], ⟨367, true, (52373/500000)⟩⟩, ⟨.polynomial 82, [63, 83], ⟨148, true, (61687/250000)⟩⟩, ⟨.polynomial 56, [22, 10], ⟨249, true, (717649/1000000)⟩⟩, ⟨.polynomial 57, [2, 28], ⟨135, true, (713871/1000000)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (713871/1000000)⟩, ⟨249, true, (717649/1000000)⟩, ⟨148, true, (61687/250000)⟩, ⟨367, true, (52373/500000)⟩, ⟨137, true, (361567/1000000)⟩, ⟨378, true, (152541/1000000)⟩, ⟨37, true, (198499/500000)⟩, ⟨356, true, (79093/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨135, true, (713871/1000000)⟩, ⟨249, true, (717649/1000000)⟩, ⟨148, true, (61687/250000)⟩, ⟨367, true, (52373/500000)⟩, ⟨137, true, (361567/1000000)⟩, ⟨378, true, (152541/1000000)⟩, ⟨37, true, (198499/500000)⟩, ⟨356, true, (79093/500000)⟩, ⟨347, false, (465101/1000000)⟩, ⟨17, true, (599/3125)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (101181/1000000)⟩, ⟨469, true, (343203/1000000)⟩, ⟨467, true, (8679/62500)⟩, ⟨456, true, (144937/1000000)⟩, ⟨279, false, (207551/500000)⟩, ⟨269, true, (150671/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (24671/200000)⟩, ⟨478, true, (162631/1000000)⟩, ⟨247, true, (368393/1000000)⟩, ⟨137, false, (573279/1000000)⟩, ⟨267, true, (54809/500000)⟩, ⟨678, true, (35231/250000)⟩, ⟨468, true, (4919/31250)⟩, ⟨169, true, (9231/62500)⟩, ⟨567, true, (4091/40000)⟩, ⟨156, true, (345291/1000000)⟩, ⟨345, false, (143321/500000)⟩, ⟨135, false, (870753/1000000)⟩, ⟨13, true, (369567/1000000)⟩, ⟨149, true, (281261/1000000)⟩, ⟨134, true, (445661/1000000)⟩, ⟨259, true, (191301/500000)⟩, ⟨89, true, (107711/200000)⟩, ⟨49, true, (217533/500000)⟩, ⟨379, true, (32687/250000)⟩, ⟨268, true, (23227/200000)⟩, ⟨129, true, (1469/12500)⟩, ⟨345, true, (129247/1000000)⟩, ⟨357, true, (43789/250000)⟩, ⟨248, true, (148029/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39, 42, 44, 53, 55, 59, 60, 61, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 58, [10, 77, 72], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 59, [78, 75, 25], ⟨48, true, (21463/62500)⟩⟩, ⟨.polynomial 60, [78, 11, 63], ⟨15, true, (4721/12500)⟩⟩, ⟨.polynomial 91, [21, 74, 10], ⟨235, true, (374541/1000000)⟩⟩, ⟨.polynomial 83, [22, 26, 7], ⟨237, true, (337719/1000000)⟩⟩, ⟨.polynomial 62, [23, 21, 73], ⟨239, true, (183513/500000)⟩⟩, ⟨.polynomial 63, [78, 77, 20], ⟨245, true, (330937/1000000)⟩⟩, ⟨.polynomial 92, [29, 44, 30], ⟨278, true, (366677/1000000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (366677/1000000)⟩, ⟨245, true, (330937/1000000)⟩, ⟨239, true, (183513/500000)⟩, ⟨237, true, (337719/1000000)⟩, ⟨235, true, (374541/1000000)⟩, ⟨15, true, (4721/12500)⟩, ⟨48, true, (21463/62500)⟩, ⟨24, true, (61297/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [77, 25, 66], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 65, [78, 77, 34], ⟨139, true, (5214/15625)⟩⟩, ⟨.polynomial 66, [29, 72, 67], ⟨489, true, (348631/1000000)⟩⟩, ⟨.polynomial 93, [37, 70, 22], ⟨569, true, (37057/125000)⟩⟩, ⟨.polynomial 3, [11, 50, 91, 13, 63], ⟨29, true, (117239/1000000)⟩⟩, ⟨.polynomial 4, [86, 14, 7, 54, 61], ⟨234, true, (138131/1000000)⟩⟩, ⟨.polynomial 6, [94, 14, 44, 10, 70], ⟨123, true, (233667/1000000)⟩⟩, ⟨.polynomial 84, [71, 58, 45, 54, 15], ⟨34, false, (818337/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, false, (818337/1000000)⟩, ⟨123, true, (233667/1000000)⟩, ⟨234, true, (138131/1000000)⟩, ⟨29, true, (117239/1000000)⟩, ⟨569, true, (37057/125000)⟩, ⟨489, true, (348631/1000000)⟩, ⟨139, true, (5214/15625)⟩, ⟨138, true, (301051/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 85, [46, 19, 22, 85, 37], ⟨36, true, (131927/1000000)⟩⟩, ⟨.polynomial 7, [56, 8, 87, 17, 60], ⟨358, true, (146047/1000000)⟩⟩, ⟨.polynomial 68, [18, 21, 58, 87, 39], ⟨356, true, (2482/15625)⟩⟩, ⟨.polynomial 69, [5, 84, 12, 89, 47], ⟨248, true, (152187/1000000)⟩⟩, ⟨.polynomial 11, [98, 87, 17, 59, 49], ⟨45, true, (56443/250000)⟩⟩, ⟨.polynomial 12, [99, 82, 97, 21, 74], ⟨357, true, (175229/1000000)⟩⟩, ⟨.polynomial 71, [22, 87, 4, 89, 67], ⟨345, true, (129487/1000000)⟩⟩, ⟨.polynomial 94, [53, 50, 20, 92, 52], ⟨16, true, (93443/500000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (93443/500000)⟩, ⟨345, true, (129487/1000000)⟩, ⟨357, true, (175229/1000000)⟩, ⟨45, true, (56443/250000)⟩, ⟨248, true, (152187/1000000)⟩, ⟨356, true, (2482/15625)⟩, ⟨358, true, (146047/1000000)⟩, ⟨36, true, (131927/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 72, [54, 85, 21, 28, 53], ⟨17, true, (196297/1000000)⟩⟩, ⟨.polynomial 86, [20, 87, 45, 61, 33], ⟨279, true, (17109/100000)⟩⟩, ⟨.polynomial 95, [46, 83, 18, 88, 41], ⟨478, true, (82343/500000)⟩⟩, ⟨.polynomial 87, [31, 89, 63, 90, 35], ⟨179, true, (98441/1000000)⟩⟩, ⟨.polynomial 15, [15, 59, 103, 29, 82], ⟨129, true, (4753/40000)⟩⟩, ⟨.polynomial 18, [6, 4, 96, 35, 61, 105, 58], ⟨47, true, (25499/125000)⟩⟩, ⟨.polynomial 20, [30, 40, 27, 48, 60, 101, 86], ⟨126, true, (5953/31250)⟩⟩, ⟨.polynomial 74, [96, 49, 13, 103, 101, 102, 59], ⟨268, true, (5879/50000)⟩⟩]
def state34 : List Endpoint := [⟨268, true, (5879/50000)⟩, ⟨126, true, (5953/31250)⟩, ⟨47, true, (25499/125000)⟩, ⟨129, true, (4753/40000)⟩, ⟨179, true, (98441/1000000)⟩, ⟨478, true, (82343/500000)⟩, ⟨279, true, (17109/100000)⟩, ⟨17, true, (196297/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [11, 101, 46, 62, 109, 32, 75], ⟨56, true, (195493/1000000)⟩⟩, ⟨.polynomial 76, [110, 37, 46, 63, 3, 102, 76], ⟨67, true, (2252/15625)⟩⟩, ⟨.polynomial 77, [111, 24, 46, 64, 69, 103, 77], ⟨69, true, (137539/500000)⟩⟩, ⟨.polynomial 96, [106, 25, 23, 20, 68, 104, 64], ⟨269, true, (156057/1000000)⟩⟩, ⟨.polynomial 22, [16, 104, 25, 54, 37, 53, 84], ⟨346, true, (159413/1000000)⟩⟩, ⟨.polynomial 97, [67, 49, 27, 114, 112, 0, 92], ⟨146, true, (20779/100000)⟩⟩, ⟨.polynomial 29, [37, 97, 39, 114, 25, 104, 92], ⟨257, true, (126489/1000000)⟩⟩, ⟨.polynomial 88, [37, 98, 28, 115, 73, 105, 93], ⟨578, true, (136377/1000000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (136377/1000000)⟩, ⟨257, true, (126489/1000000)⟩, ⟨146, true, (20779/100000)⟩, ⟨346, true, (159413/1000000)⟩, ⟨269, true, (156057/1000000)⟩, ⟨69, true, (137539/500000)⟩, ⟨67, true, (2252/15625)⟩, ⟨56, true, (195493/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨578, true, (136377/1000000)⟩, ⟨257, true, (126489/1000000)⟩, ⟨146, true, (20779/100000)⟩, ⟨346, true, (159413/1000000)⟩, ⟨269, true, (156057/1000000)⟩, ⟨69, true, (137539/500000)⟩, ⟨67, true, (2252/15625)⟩, ⟨56, true, (195493/1000000)⟩, ⟨268, true, (5879/50000)⟩, ⟨126, true, (5953/31250)⟩, ⟨47, true, (25499/125000)⟩, ⟨129, true, (4753/40000)⟩, ⟨179, true, (98441/1000000)⟩, ⟨478, true, (82343/500000)⟩, ⟨279, true, (17109/100000)⟩, ⟨17, true, (196297/1000000)⟩, ⟨16, true, (93443/500000)⟩, ⟨345, true, (129487/1000000)⟩, ⟨357, true, (175229/1000000)⟩, ⟨248, true, (152187/1000000)⟩, ⟨356, true, (2482/15625)⟩, ⟨358, true, (146047/1000000)⟩, ⟨36, true, (131927/1000000)⟩, ⟨34, false, (818337/1000000)⟩, ⟨139, true, (5214/15625)⟩, ⟨138, true, (301051/1000000)⟩, ⟨245, true, (330937/1000000)⟩, ⟨237, true, (337719/1000000)⟩, ⟨15, true, (4721/12500)⟩, ⟨48, true, (21463/62500)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (713871/1000000)⟩, ⟨249, true, (717649/1000000)⟩, ⟨148, true, (61687/250000)⟩, ⟨367, true, (52373/500000)⟩, ⟨137, true, (361567/1000000)⟩, ⟨378, true, (152541/1000000)⟩, ⟨37, true, (198499/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨469, true, (343203/1000000)⟩, ⟨456, true, (144937/1000000)⟩, ⟨678, true, (35231/250000)⟩, ⟨169, true, (9231/62500)⟩, ⟨135, false, (870753/1000000)⟩, ⟨13, true, (369567/1000000)⟩, ⟨379, true, (32687/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 30, 31, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 52, 54, 63, 65, 69, 70, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 79, [33, 72, 25, 39, 74, 42, 47], ⟨689, true, (194181/1000000)⟩⟩, ⟨.polynomial 32, [83, 13, 29, 46, 45, 64, 44], ⟨79, true, (78031/500000)⟩⟩, ⟨.polynomial 33, [33, 63, 27, 65, 23, 14, 51], ⟨379, true, (65727/500000)⟩⟩, ⟨.polynomial 34, [25, 84, 6], ⟨34, true, (19217/50000)⟩⟩, ⟨.polynomial 35, [14, 2, 70], ⟨49, true, (226527/500000)⟩⟩, ⟨.polynomial 36, [85, 20, 70], ⟨15, true, (382297/1000000)⟩⟩, ⟨.polynomial 38, [86, 4, 69], ⟨59, true, (171031/500000)⟩⟩, ⟨.polynomial 98, [23, 85, 69], ⟨18, true, (186443/500000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (186443/500000)⟩, ⟨59, true, (171031/500000)⟩, ⟨15, true, (382297/1000000)⟩, ⟨49, true, (226527/500000)⟩, ⟨34, true, (19217/50000)⟩, ⟨379, true, (65727/500000)⟩, ⟨79, true, (78031/500000)⟩, ⟨689, true, (194181/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [14, 86, 49], ⟨78, true, (94513/250000)⟩⟩, ⟨.polynomial 81, [87, 14, 8], ⟨89, true, (562259/1000000)⟩⟩, ⟨.polynomial 42, [11, 24, 73], ⟨259, true, (390579/1000000)⟩⟩, ⟨.polynomial 89, [14, 84, 13], ⟨134, true, (460203/1000000)⟩⟩, ⟨.polynomial 90, [79, 78, 24], ⟨149, true, (284441/1000000)⟩⟩, ⟨.polynomial 46, [26, 79, 74], ⟨489, true, (175343/500000)⟩⟩, ⟨.polynomial 48, [14, 77, 75], ⟨589, true, (322377/1000000)⟩⟩, ⟨.polynomial 53, [9], ⟨13, true, (382297/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (382297/1000000)⟩, ⟨589, true, (322377/1000000)⟩, ⟨489, true, (175343/500000)⟩, ⟨149, true, (284441/1000000)⟩, ⟨134, true, (460203/1000000)⟩, ⟨259, true, (390579/1000000)⟩, ⟨89, true, (562259/1000000)⟩, ⟨78, true, (94513/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [4], ⟨145, false, (539797/1000000)⟩⟩, ⟨.polynomial 55, [34], ⟨135, false, (870513/1000000)⟩⟩, ⟨.polynomial 55, [49], ⟨345, false, (286129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 22, 100, 41, 13, 50, 90], ⟨156, true, (348543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 23, 101, 42, 100, 38, 90], ⟨567, true, (12793/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 24, 102, 43, 36, 56, 88], ⟨167, true, (143643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [45, 25, 103, 44, 101, 46, 9], ⟨169, true, (9451/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 95, 28, 45, 52, 97, 9], ⟨468, true, (40481/250000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (40481/250000)⟩, ⟨169, true, (9451/62500)⟩, ⟨167, true, (143643/1000000)⟩, ⟨567, true, (12793/125000)⟩, ⟨156, true, (348543/1000000)⟩, ⟨345, false, (286129/1000000)⟩, ⟨135, false, (870513/1000000)⟩, ⟨145, false, (539797/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 96, 29, 46, 15, 60, 85], ⟨678, true, (144603/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 90, 40, 105, 63, 100, 34], ⟨267, true, (110611/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [83, 91, 41, 106, 10, 8], ⟨137, false, (571313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [83, 90, 25, 107, 57, 53, 59], ⟨247, true, (92551/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [84, 91, 26, 108, 109, 68, 67], ⟨467, true, (140537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [75, 4, 107, 35, 113, 56, 106], ⟨236, true, (123939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 32, 39, 106, 107, 104, 55], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [85, 97, 45, 3, 85], ⟨279, false, (413291/1000000)⟩⟩]
def state39 : List Endpoint := [⟨279, false, (413291/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (123939/1000000)⟩, ⟨467, true, (140537/1000000)⟩, ⟨247, true, (92551/250000)⟩, ⟨137, false, (571313/1000000)⟩, ⟨267, true, (110611/1000000)⟩, ⟨678, true, (144603/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [85, 94, 40, 41, 64, 19, 18], ⟨469, true, (347611/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [86, 95, 41, 42, 47, 45, 94], ⟨679, true, (51217/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 33, 38, 42, 60, 103, 102], ⟨456, true, (145713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [82, 37, 108, 38, 119, 65, 118], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 16, 109, 56, 18], ⟨156, false, (123733/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 102, 72, 55, 21, 31], ⟨17, true, (49907/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [20, 103, 73, 56, 19, 85], ⟨347, false, (9267/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 17, 73, 112, 23, 76], ⟨36, true, (26943/200000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (26943/200000)⟩, ⟨347, false, (9267/20000)⟩, ⟨17, true, (49907/250000)⟩, ⟨156, false, (123733/200000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (145713/1000000)⟩, ⟨679, true, (51217/500000)⟩, ⟨469, true, (347611/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨36, true, (26943/200000)⟩, ⟨347, false, (9267/20000)⟩, ⟨17, true, (49907/250000)⟩, ⟨156, false, (123733/200000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (145713/1000000)⟩, ⟨679, true, (51217/500000)⟩, ⟨469, true, (347611/1000000)⟩, ⟨279, false, (413291/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (123939/1000000)⟩, ⟨467, true, (140537/1000000)⟩, ⟨247, true, (92551/250000)⟩, ⟨137, false, (571313/1000000)⟩, ⟨267, true, (110611/1000000)⟩, ⟨678, true, (144603/1000000)⟩, ⟨468, true, (40481/250000)⟩, ⟨169, true, (9451/62500)⟩, ⟨167, true, (143643/1000000)⟩, ⟨567, true, (12793/125000)⟩, ⟨156, true, (348543/1000000)⟩, ⟨345, false, (286129/1000000)⟩, ⟨135, false, (870513/1000000)⟩, ⟨145, false, (539797/1000000)⟩, ⟨13, true, (382297/1000000)⟩, ⟨589, true, (322377/1000000)⟩, ⟨489, true, (175343/500000)⟩, ⟨149, true, (284441/1000000)⟩, ⟨134, true, (460203/1000000)⟩, ⟨259, true, (390579/1000000)⟩, ⟨89, true, (562259/1000000)⟩, ⟨18, true, (186443/500000)⟩, ⟨59, true, (171031/500000)⟩, ⟨49, true, (226527/500000)⟩, ⟨34, true, (19217/50000)⟩, ⟨379, true, (65727/500000)⟩, ⟨578, true, (136377/1000000)⟩, ⟨346, true, (159413/1000000)⟩, ⟨269, true, (156057/1000000)⟩, ⟨56, true, (195493/1000000)⟩, ⟨268, true, (5879/50000)⟩, ⟨129, true, (4753/40000)⟩, ⟨179, true, (98441/1000000)⟩, ⟨345, true, (129487/1000000)⟩, ⟨357, true, (175229/1000000)⟩, ⟨248, true, (152187/1000000)⟩, ⟨358, true, (146047/1000000)⟩, ⟨139, true, (5214/15625)⟩, ⟨138, true, (301051/1000000)⟩, ⟨48, true, (21463/62500)⟩, ⟨135, true, (713871/1000000)⟩, ⟨367, true, (52373/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 40, 43, 44, 47, 48, 51, 52, 57, 58, 59, 61, 64, 65, 69, 71, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 18, 51, 79, 50, 44], ⟨356, true, (159407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 72, 74, 77, 35, 89, 25], ⟨37, true, (408039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 44, 74, 75, 51, 33, 32], ⟨78, true, (387187/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [6, 21, 22, 74, 49, 51, 12], ⟨378, true, (153031/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 71, 73, 40, 54, 52, 51], ⟨137, true, (181541/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 72, 74, 41, 4, 14, 83], ⟨367, true, (52457/500000)⟩⟩, ⟨.polynomial 82, [32, 63], ⟨148, true, (62667/250000)⟩⟩, ⟨.polynomial 56, [21, 13], ⟨249, true, (143979/200000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (143979/200000)⟩, ⟨148, true, (62667/250000)⟩, ⟨367, true, (52457/500000)⟩, ⟨137, true, (181541/500000)⟩, ⟨378, true, (153031/1000000)⟩, ⟨78, true, (387187/1000000)⟩, ⟨37, true, (408039/1000000)⟩, ⟨356, true, (159407/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [2, 27], ⟨135, true, (178527/250000)⟩⟩, ⟨.polynomial 58, [13, 96, 91], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 99, [10, 97, 47], ⟨34, true, (48391/125000)⟩⟩, ⟨.polynomial 59, [98, 95, 27], ⟨48, true, (86981/250000)⟩⟩, ⟨.polynomial 60, [98, 14, 83], ⟨15, true, (96407/250000)⟩⟩, ⟨.polynomial 91, [23, 94, 12], ⟨235, true, (188173/500000)⟩⟩, ⟨.polynomial 83, [24, 28, 8], ⟨237, true, (42433/125000)⟩⟩, ⟨.polynomial 62, [25, 53, 93], ⟨239, true, (93249/250000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (93249/250000)⟩, ⟨237, true, (42433/125000)⟩, ⟨235, true, (188173/500000)⟩, ⟨15, true, (96407/250000)⟩, ⟨48, true, (86981/250000)⟩, ⟨34, true, (48391/125000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (178527/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [98, 97, 21], ⟨245, true, (331713/1000000)⟩⟩, ⟨.polynomial 92, [31, 57, 32], ⟨278, true, (186397/500000)⟩⟩, ⟨.polynomial 64, [97, 27, 86], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 65, [98, 97, 36], ⟨139, true, (5269/15625)⟩⟩, ⟨.polynomial 93, [39, 89, 26], ⟨569, true, (148889/500000)⟩⟩, ⟨.polynomial 3, [11, 62, 110, 13, 82], ⟨29, true, (5897/50000)⟩⟩, ⟨.polynomial 4, [105, 14, 6, 67, 80], ⟨234, true, (141147/1000000)⟩⟩, ⟨.polynomial 6, [113, 14, 47, 9, 89], ⟨123, true, (239919/1000000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (239919/1000000)⟩, ⟨234, true, (141147/1000000)⟩, ⟨29, true, (5897/50000)⟩, ⟨569, true, (148889/500000)⟩, ⟨139, true, (5269/15625)⟩, ⟨138, true, (12043/40000)⟩, ⟨278, true, (186397/500000)⟩, ⟨245, true, (331713/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 84, [90, 77, 48, 67, 15], ⟨34, false, (815633/1000000)⟩⟩, ⟨.polynomial 85, [49, 19, 23, 104, 38], ⟨36, true, (1093/8000)⟩⟩, ⟨.polynomial 7, [69, 7, 106, 17, 79], ⟨358, true, (73091/500000)⟩⟩, ⟨.polynomial 68, [18, 21, 71, 106, 40], ⟨356, true, (7983/50000)⟩⟩, ⟨.polynomial 69, [5, 103, 11, 108, 49], ⟨248, true, (38423/250000)⟩⟩, ⟨.polynomial 11, [117, 106, 16, 72, 51], ⟨45, true, (227121/1000000)⟩⟩, ⟨.polynomial 12, [118, 101, 116, 21, 93], ⟨357, true, (87631/500000)⟩⟩, ⟨.polynomial 71, [22, 106, 4, 108, 86], ⟨345, true, (129559/1000000)⟩⟩]
def state44 : List Endpoint := [⟨345, true, (129559/1000000)⟩, ⟨357, true, (87631/500000)⟩, ⟨45, true, (227121/1000000)⟩, ⟨248, true, (38423/250000)⟩, ⟨356, true, (7983/50000)⟩, ⟨358, true, (73091/500000)⟩, ⟨36, true, (1093/8000)⟩, ⟨34, false, (815633/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨345, true, (129559/1000000)⟩, ⟨357, true, (87631/500000)⟩, ⟨45, true, (227121/1000000)⟩, ⟨248, true, (38423/250000)⟩, ⟨356, true, (7983/50000)⟩, ⟨358, true, (73091/500000)⟩, ⟨36, true, (1093/8000)⟩, ⟨34, false, (815633/1000000)⟩, ⟨123, true, (239919/1000000)⟩, ⟨29, true, (5897/50000)⟩, ⟨569, true, (148889/500000)⟩, ⟨139, true, (5269/15625)⟩, ⟨138, true, (12043/40000)⟩, ⟨278, true, (186397/500000)⟩, ⟨245, true, (331713/1000000)⟩, ⟨237, true, (42433/125000)⟩, ⟨15, true, (96407/250000)⟩, ⟨48, true, (86981/250000)⟩, ⟨34, true, (48391/125000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (178527/250000)⟩, ⟨249, true, (143979/200000)⟩, ⟨148, true, (62667/250000)⟩, ⟨367, true, (52457/500000)⟩, ⟨137, true, (181541/500000)⟩, ⟨378, true, (153031/1000000)⟩, ⟨78, true, (387187/1000000)⟩, ⟨37, true, (408039/1000000)⟩, ⟨347, false, (9267/20000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (145713/1000000)⟩, ⟨469, true, (347611/1000000)⟩, ⟨279, false, (413291/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (123939/1000000)⟩, ⟨467, true, (140537/1000000)⟩, ⟨247, true, (92551/250000)⟩, ⟨156, true, (348543/1000000)⟩, ⟨345, false, (286129/1000000)⟩, ⟨135, false, (870513/1000000)⟩, ⟨13, true, (382297/1000000)⟩, ⟨589, true, (322377/1000000)⟩, ⟨489, true, (175343/500000)⟩, ⟨149, true, (284441/1000000)⟩, ⟨134, true, (460203/1000000)⟩, ⟨259, true, (390579/1000000)⟩, ⟨89, true, (562259/1000000)⟩, ⟨59, true, (171031/500000)⟩, ⟨49, true, (226527/500000)⟩, ⟨379, true, (65727/500000)⟩, ⟨56, true, (195493/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 37, 39, 40, 41, 42, 43, 44, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 100, [40, 76, 16, 44, 39], ⟨14, true, (326391/1000000)⟩⟩, ⟨.polynomial 94, [41, 38, 17, 79, 40], ⟨16, true, (38853/200000)⟩⟩, ⟨.polynomial 72, [42, 72, 18, 26, 41], ⟨17, true, (201683/1000000)⟩⟩, ⟨.polynomial 86, [18, 74, 39, 52, 31], ⟨279, true, (86581/500000)⟩⟩, ⟨.polynomial 95, [40, 70, 17, 75, 36], ⟨478, true, (167191/1000000)⟩⟩, ⟨.polynomial 87, [29, 76, 54, 77, 33], ⟨179, true, (99259/1000000)⟩⟩, ⟨.polynomial 15, [15, 49, 90, 27, 69], ⟨129, true, (29939/250000)⟩⟩, ⟨.polynomial 101, [85, 54, 84, 23, 18, 57, 72], ⟨169, true, (152423/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (152423/1000000)⟩, ⟨129, true, (29939/250000)⟩, ⟨179, true, (99259/1000000)⟩, ⟨478, true, (167191/1000000)⟩, ⟨279, true, (86581/500000)⟩, ⟨17, true, (201683/1000000)⟩, ⟨16, true, (38853/200000)⟩, ⟨14, true, (326391/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 18, [8, 5, 84, 35, 52, 93, 47], ⟨47, true, (104979/500000)⟩⟩, ⟨.polynomial 20, [29, 38, 25, 43, 49, 89, 74], ⟨126, true, (193297/1000000)⟩⟩, ⟨.polynomial 74, [84, 44, 15, 91, 89, 90, 48], ⟨268, true, (14753/125000)⟩⟩, ⟨.polynomial 75, [13, 89, 41, 51, 97, 31, 63], ⟨56, true, (49667/250000)⟩⟩, ⟨.polynomial 76, [98, 36, 47, 52, 3, 90, 64], ⟨67, true, (9277/62500)⟩⟩, ⟨.polynomial 77, [99, 24, 44, 53, 61, 91, 65], ⟨69, true, (286249/1000000)⟩⟩, ⟨.polynomial 96, [94, 25, 24, 22, 59, 92, 53], ⟨269, true, (79911/500000)⟩⟩, ⟨.polynomial 22, [18, 92, 57, 49, 36, 48, 72], ⟨346, true, (16041/100000)⟩⟩]
def state46 : List Endpoint := [⟨346, true, (16041/100000)⟩, ⟨269, true, (79911/500000)⟩, ⟨69, true, (286249/1000000)⟩, ⟨67, true, (9277/62500)⟩, ⟨56, true, (49667/250000)⟩, ⟨268, true, (14753/125000)⟩, ⟨126, true, (193297/1000000)⟩, ⟨47, true, (104979/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 97, [56, 47, 27, 102, 100, 0, 80], ⟨146, true, (10779/50000)⟩⟩, ⟨.polynomial 29, [36, 85, 38, 102, 26, 92, 80], ⟨257, true, (126821/1000000)⟩⟩, ⟨.polynomial 88, [35, 86, 60, 103, 64, 93, 81], ⟨578, true, (34933/250000)⟩⟩, ⟨.polynomial 79, [41, 96, 31, 50, 98, 11, 71], ⟨689, true, (197149/1000000)⟩⟩, ⟨.polynomial 102, [38, 14, 19, 69, 60, 91, 72], ⟨79, true, (32423/200000)⟩⟩, ⟨.polynomial 33, [41, 87, 33, 89, 26, 15, 75], ⟨379, true, (32911/250000)⟩⟩, ⟨.polynomial 103, [36, 2, 102, 64, 103, 63, 79], ⟨456, true, (73013/500000)⟩⟩, ⟨.polynomial 34, [29, 109, 7], ⟨34, true, (78007/200000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (78007/200000)⟩, ⟨456, true, (73013/500000)⟩, ⟨379, true, (32911/250000)⟩, ⟨79, true, (32423/200000)⟩, ⟨689, true, (197149/1000000)⟩, ⟨578, true, (34933/250000)⟩, ⟨257, true, (126821/1000000)⟩, ⟨146, true, (10779/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [15, 3, 95], ⟨49, true, (465073/1000000)⟩⟩, ⟨.polynomial 36, [110, 22, 95], ⟨15, true, (387683/1000000)⟩⟩, ⟨.polynomial 38, [111, 5, 94], ⟨59, true, (69623/200000)⟩⟩, ⟨.polynomial 98, [25, 110, 94], ⟨18, true, (76053/200000)⟩⟩, ⟨.polynomial 81, [111, 14, 8], ⟨89, true, (288199/500000)⟩⟩, ⟨.polynomial 40, [110, 109, 6], ⟨245, true, (166013/500000)⟩⟩, ⟨.polynomial 42, [12, 26, 98], ⟨259, true, (392983/1000000)⟩⟩, ⟨.polynomial 89, [15, 109, 14], ⟨134, true, (46899/100000)⟩⟩]
def state48 : List Endpoint := [⟨134, true, (46899/100000)⟩, ⟨259, true, (392983/1000000)⟩, ⟨245, true, (166013/500000)⟩, ⟨89, true, (288199/500000)⟩, ⟨18, true, (76053/200000)⟩, ⟨59, true, (69623/200000)⟩, ⟨15, true, (387683/1000000)⟩, ⟨49, true, (465073/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨134, true, (46899/100000)⟩, ⟨259, true, (392983/1000000)⟩, ⟨245, true, (166013/500000)⟩, ⟨89, true, (288199/500000)⟩, ⟨18, true, (76053/200000)⟩, ⟨59, true, (69623/200000)⟩, ⟨15, true, (387683/1000000)⟩, ⟨49, true, (465073/1000000)⟩, ⟨34, true, (78007/200000)⟩, ⟨456, true, (73013/500000)⟩, ⟨379, true, (32911/250000)⟩, ⟨79, true, (32423/200000)⟩, ⟨689, true, (197149/1000000)⟩, ⟨578, true, (34933/250000)⟩, ⟨146, true, (10779/50000)⟩, ⟨346, true, (16041/100000)⟩, ⟨269, true, (79911/500000)⟩, ⟨69, true, (286249/1000000)⟩, ⟨67, true, (9277/62500)⟩, ⟨56, true, (49667/250000)⟩, ⟨268, true, (14753/125000)⟩, ⟨126, true, (193297/1000000)⟩, ⟨169, true, (152423/1000000)⟩, ⟨129, true, (29939/250000)⟩, ⟨179, true, (99259/1000000)⟩, ⟨478, true, (167191/1000000)⟩, ⟨279, true, (86581/500000)⟩, ⟨17, true, (201683/1000000)⟩, ⟨14, true, (326391/1000000)⟩, ⟨345, true, (129559/1000000)⟩, ⟨357, true, (87631/500000)⟩, ⟨248, true, (38423/250000)⟩, ⟨356, true, (7983/50000)⟩, ⟨358, true, (73091/500000)⟩, ⟨36, true, (1093/8000)⟩, ⟨34, false, (815633/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨237, true, (42433/125000)⟩, ⟨48, true, (86981/250000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (178527/250000)⟩, ⟨249, true, (143979/200000)⟩, ⟨367, true, (52457/500000)⟩, ⟨137, true, (181541/500000)⟩, ⟨378, true, (153031/1000000)⟩, ⟨78, true, (387187/1000000)⟩, ⟨37, true, (408039/1000000)⟩, ⟨26, true, (15067/125000)⟩, ⟨469, true, (347611/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 44, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59, 61, 63, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [76, 75, 22], ⟨139, true, (338423/1000000)⟩⟩, ⟨.polynomial 90, [71, 70, 25], ⟨149, true, (285259/1000000)⟩⟩, ⟨.polynomial 46, [27, 71, 66], ⟨489, true, (353191/1000000)⟩⟩, ⟨.polynomial 48, [16, 69, 67], ⟨589, true, (81433/250000)⟩⟩, ⟨.polynomial 53, [10], ⟨13, true, (387683/1000000)⟩⟩, ⟨.polynomial 54, [5], ⟨145, false, (53101/100000)⟩⟩, ⟨.polynomial 55, [35], ⟨135, false, (870441/1000000)⟩⟩, ⟨.polynomial 55, [47], ⟨345, false, (71473/250000)⟩⟩]
def state49 : List Endpoint := [⟨345, false, (71473/250000)⟩, ⟨135, false, (870441/1000000)⟩, ⟨145, false, (53101/100000)⟩, ⟨13, true, (387683/1000000)⟩, ⟨589, true, (81433/250000)⟩, ⟨489, true, (353191/1000000)⟩, ⟨149, true, (285259/1000000)⟩, ⟨139, true, (338423/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [43, 23, 92, 42, 14, 48, 82], ⟨156, true, (174993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [44, 24, 93, 43, 92, 39, 82], ⟨567, true, (102379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [45, 25, 94, 44, 37, 53, 80], ⟨167, true, (145169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [46, 26, 95, 45, 93, 10, 9], ⟨169, true, (38297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 87, 29, 46, 50, 89, 9], ⟨468, true, (82149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 88, 30, 47, 58, 57, 77], ⟨678, true, (29319/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 82, 41, 97, 61, 92, 35], ⟨267, true, (111013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 83, 42, 98, 23, 44, 15], ⟨347, true, (53523/250000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (53523/250000)⟩, ⟨267, true, (111013/1000000)⟩, ⟨678, true, (29319/200000)⟩, ⟨468, true, (82149/500000)⟩, ⟨169, true, (38297/250000)⟩, ⟨167, true, (145169/1000000)⟩, ⟨567, true, (102379/1000000)⟩, ⟨156, true, (174993/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [76, 84, 43, 99, 11, 9], ⟨137, false, (570503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 83, 28, 100, 56, 19, 58], ⟨247, true, (92761/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [77, 84, 29, 101, 102, 27, 66], ⟨467, true, (70951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [68, 5, 100, 37, 106, 56, 99], ⟨236, true, (388/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 34, 41, 99, 100, 97, 56], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 90, 47, 3, 78], ⟨279, false, (412451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 87, 42, 43, 63, 20, 19], ⟨469, true, (349199/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [79, 88, 43, 44, 49, 47, 87], ⟨679, true, (102783/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (102783/1000000)⟩, ⟨469, true, (349199/1000000)⟩, ⟨279, false, (412451/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (388/3125)⟩, ⟨467, true, (70951/500000)⟩, ⟨247, true, (92761/250000)⟩, ⟨137, false, (570503/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [79, 36, 40, 44, 26, 96, 95], ⟨456, true, (146763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [75, 39, 101, 40, 112, 64, 111], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 17, 102, 58, 19], ⟨156, false, (617781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 95, 70, 57, 22, 33], ⟨17, true, (50783/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [21, 96, 71, 58, 20, 78], ⟨347, false, (462473/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 18, 71, 105, 24, 75], ⟨36, true, (137809/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 19, 72, 106, 70, 60], ⟨356, true, (39973/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 99, 101, 104, 39, 116, 26], ⟨37, true, (206481/500000)⟩⟩]
def state52 : List Endpoint := [⟨37, true, (206481/500000)⟩, ⟨356, true, (39973/250000)⟩, ⟨36, true, (137809/1000000)⟩, ⟨347, false, (462473/1000000)⟩, ⟨17, true, (50783/250000)⟩, ⟨156, false, (617781/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (146763/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [86, 56, 101, 102, 70, 36, 35], ⟨78, true, (78781/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [6, 22, 23, 101, 66, 69, 12], ⟨378, true, (153209/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [85, 98, 100, 47, 74, 70, 33], ⟨137, true, (72849/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [86, 99, 101, 48, 4, 14, 110], ⟨367, true, (104979/1000000)⟩⟩, ⟨.polynomial 56, [21, 12], ⟨249, true, (360323/500000)⟩⟩, ⟨.polynomial 57, [1, 27], ⟨135, true, (22319/31250)⟩⟩, ⟨.polynomial 58, [12, 122, 117], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 99, [9, 123, 54], ⟨34, true, (391219/1000000)⟩⟩]
def state53 : List Endpoint := [⟨34, true, (391219/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨135, true, (22319/31250)⟩, ⟨249, true, (360323/500000)⟩, ⟨367, true, (104979/1000000)⟩, ⟨137, true, (72849/200000)⟩, ⟨378, true, (153209/1000000)⟩, ⟨78, true, (78781/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨34, true, (391219/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨135, true, (22319/31250)⟩, ⟨249, true, (360323/500000)⟩, ⟨367, true, (104979/1000000)⟩, ⟨137, true, (72849/200000)⟩, ⟨378, true, (153209/1000000)⟩, ⟨78, true, (78781/200000)⟩, ⟨37, true, (206481/500000)⟩, ⟨356, true, (39973/250000)⟩, ⟨347, false, (462473/1000000)⟩, ⟨17, true, (50783/250000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (146763/1000000)⟩, ⟨679, true, (102783/1000000)⟩, ⟨469, true, (349199/1000000)⟩, ⟨279, false, (412451/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (388/3125)⟩, ⟨467, true, (70951/500000)⟩, ⟨247, true, (92761/250000)⟩, ⟨137, false, (570503/1000000)⟩, ⟨347, true, (53523/250000)⟩, ⟨267, true, (111013/1000000)⟩, ⟨678, true, (29319/200000)⟩, ⟨468, true, (82149/500000)⟩, ⟨169, true, (38297/250000)⟩, ⟨567, true, (102379/1000000)⟩, ⟨156, true, (174993/500000)⟩, ⟨345, false, (71473/250000)⟩, ⟨135, false, (870441/1000000)⟩, ⟨13, true, (387683/1000000)⟩, ⟨589, true, (81433/250000)⟩, ⟨489, true, (353191/1000000)⟩, ⟨149, true, (285259/1000000)⟩, ⟨134, true, (46899/100000)⟩, ⟨259, true, (392983/1000000)⟩, ⟨89, true, (288199/500000)⟩, ⟨59, true, (69623/200000)⟩, ⟨49, true, (465073/1000000)⟩, ⟨379, true, (32911/250000)⟩, ⟨269, true, (79911/500000)⟩, ⟨56, true, (49667/250000)⟩, ⟨268, true, (14753/125000)⟩, ⟨129, true, (29939/250000)⟩, ⟨14, true, (326391/1000000)⟩, ⟨345, true, (129559/1000000)⟩, ⟨248, true, (38423/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 43, 45, 47, 50, 56, 59, 60, 63, 68, 69, 71, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 59, [83, 80, 25], ⟨48, true, (175149/500000)⟩⟩, ⟨.polynomial 60, [83, 12, 68], ⟨15, true, (97283/250000)⟩⟩, ⟨.polynomial 91, [20, 79, 11], ⟨235, true, (94263/250000)⟩⟩, ⟨.polynomial 83, [21, 26, 7], ⟨237, true, (42519/125000)⟩⟩, ⟨.polynomial 62, [22, 45, 78], ⟨239, true, (188491/500000)⟩⟩, ⟨.polynomial 63, [83, 82, 18], ⟨245, true, (332763/1000000)⟩⟩, ⟨.polynomial 92, [29, 49, 30], ⟨278, true, (23477/62500)⟩⟩, ⟨.polynomial 0, [29, 47, 75], ⟨349, true, (27421/62500)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (27421/62500)⟩, ⟨278, true, (23477/62500)⟩, ⟨245, true, (332763/1000000)⟩, ⟨239, true, (188491/500000)⟩, ⟨237, true, (42519/125000)⟩, ⟨235, true, (94263/250000)⟩, ⟨15, true, (97283/250000)⟩, ⟨48, true, (175149/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [83, 25, 72], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 65, [84, 83, 35], ⟨139, true, (84797/250000)⟩⟩, ⟨.polynomial 93, [37, 75, 24], ⟨569, true, (149081/500000)⟩⟩, ⟨.polynomial 3, [12, 55, 96, 14, 68], ⟨29, true, (118347/1000000)⟩⟩, ⟨.polynomial 4, [91, 15, 7, 59, 66], ⟨234, true, (142567/1000000)⟩⟩, ⟨.polynomial 6, [99, 15, 44, 10, 75], ⟨123, true, (121277/500000)⟩⟩, ⟨.polynomial 84, [76, 63, 45, 60, 16], ⟨34, false, (814503/1000000)⟩⟩, ⟨.polynomial 85, [46, 19, 23, 90, 36], ⟨36, true, (4333/31250)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (4333/31250)⟩, ⟨34, false, (814503/1000000)⟩, ⟨123, true, (121277/500000)⟩, ⟨234, true, (142567/1000000)⟩, ⟨29, true, (118347/1000000)⟩, ⟨569, true, (149081/500000)⟩, ⟨139, true, (84797/250000)⟩, ⟨138, true, (301077/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [62, 7, 92, 18, 65], ⟨358, true, (5849/40000)⟩⟩, ⟨.polynomial 8, [93, 7, 9, 8, 66], ⟨389, true, (226959/1000000)⟩⟩, ⟨.polynomial 104, [63, 51, 17, 52, 78], ⟨148, true, (51289/200000)⟩⟩, ⟨.polynomial 69, [6, 90, 13, 95, 48], ⟨248, true, (154623/1000000)⟩⟩, ⟨.polynomial 11, [104, 93, 18, 66, 50], ⟨45, true, (227693/1000000)⟩⟩, ⟨.polynomial 12, [105, 88, 103, 23, 80], ⟨357, true, (43819/250000)⟩⟩, ⟨.polynomial 71, [24, 93, 5, 95, 73], ⟨345, true, (25917/200000)⟩⟩, ⟨.polynomial 100, [54, 96, 21, 58, 53], ⟨14, true, (13357/40000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (13357/40000)⟩, ⟨345, true, (25917/200000)⟩, ⟨357, true, (43819/250000)⟩, ⟨45, true, (227693/1000000)⟩, ⟨248, true, (154623/1000000)⟩, ⟨148, true, (51289/200000)⟩, ⟨389, true, (226959/1000000)⟩, ⟨358, true, (5849/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 94, [55, 52, 22, 99, 54], ⟨16, true, (98727/500000)⟩⟩, ⟨.polynomial 72, [56, 92, 23, 30, 55], ⟨17, true, (204257/1000000)⟩⟩, ⟨.polynomial 86, [22, 94, 46, 66, 36], ⟨279, true, (8701/50000)⟩⟩, ⟨.polynomial 95, [47, 90, 20, 95, 43], ⟨478, true, (168361/1000000)⟩⟩, ⟨.polynomial 87, [33, 96, 68, 97, 38], ⟨179, true, (99719/1000000)⟩⟩, ⟨.polynomial 15, [17, 63, 110, 32, 89], ⟨129, true, (30023/250000)⟩⟩, ⟨.polynomial 101, [105, 68, 104, 28, 20, 72, 92], ⟨169, true, (77553/500000)⟩⟩, ⟨.polynomial 18, [8, 5, 104, 39, 66, 113, 61], ⟨47, true, (212881/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (212881/1000000)⟩, ⟨169, true, (77553/500000)⟩, ⟨129, true, (30023/250000)⟩, ⟨179, true, (99719/1000000)⟩, ⟨478, true, (168361/1000000)⟩, ⟨279, true, (8701/50000)⟩, ⟨17, true, (204257/1000000)⟩, ⟨16, true, (98727/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 20, [34, 44, 30, 50, 63, 109, 94], ⟨126, true, (194481/1000000)⟩⟩, ⟨.polynomial 74, [104, 51, 16, 111, 109, 110, 62], ⟨268, true, (1847/15625)⟩⟩, ⟨.polynomial 105, [35, 109, 112, 65, 117, 20, 83], ⟨26, true, (1888/15625)⟩⟩, ⟨.polynomial 75, [14, 110, 48, 66, 118, 37, 84], ⟨56, true, (25051/125000)⟩⟩, ⟨.polynomial 76, [119, 41, 55, 67, 4, 111, 85], ⟨67, true, (150743/1000000)⟩⟩, ⟨.polynomial 77, [120, 27, 52, 68, 76, 112, 86], ⟨69, true, (18219/62500)⟩⟩, ⟨.polynomial 96, [115, 28, 27, 24, 74, 113, 68], ⟨269, true, (161311/1000000)⟩⟩, ⟨.polynomial 22, [19, 113, 72, 57, 42, 56, 93], ⟨346, true, (40263/250000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (40263/250000)⟩, ⟨269, true, (161311/1000000)⟩, ⟨69, true, (18219/62500)⟩, ⟨67, true, (150743/1000000)⟩, ⟨56, true, (25051/125000)⟩, ⟨26, true, (1888/15625)⟩, ⟨268, true, (1847/15625)⟩, ⟨126, true, (194481/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨346, true, (40263/250000)⟩, ⟨269, true, (161311/1000000)⟩, ⟨69, true, (18219/62500)⟩, ⟨67, true, (150743/1000000)⟩, ⟨56, true, (25051/125000)⟩, ⟨26, true, (1888/15625)⟩, ⟨268, true, (1847/15625)⟩, ⟨126, true, (194481/1000000)⟩, ⟨47, true, (212881/1000000)⟩, ⟨169, true, (77553/500000)⟩, ⟨129, true, (30023/250000)⟩, ⟨179, true, (99719/1000000)⟩, ⟨478, true, (168361/1000000)⟩, ⟨279, true, (8701/50000)⟩, ⟨17, true, (204257/1000000)⟩, ⟨16, true, (98727/500000)⟩, ⟨14, true, (13357/40000)⟩, ⟨345, true, (25917/200000)⟩, ⟨357, true, (43819/250000)⟩, ⟨248, true, (154623/1000000)⟩, ⟨148, true, (51289/200000)⟩, ⟨389, true, (226959/1000000)⟩, ⟨358, true, (5849/40000)⟩, ⟨36, true, (4333/31250)⟩, ⟨34, false, (814503/1000000)⟩, ⟨29, true, (118347/1000000)⟩, ⟨139, true, (84797/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨245, true, (332763/1000000)⟩, ⟨237, true, (42519/125000)⟩, ⟨48, true, (175149/500000)⟩, ⟨34, true, (391219/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨135, true, (22319/31250)⟩, ⟨249, true, (360323/500000)⟩, ⟨367, true, (104979/1000000)⟩, ⟨137, true, (72849/200000)⟩, ⟨378, true, (153209/1000000)⟩, ⟨78, true, (78781/200000)⟩, ⟨37, true, (206481/500000)⟩, ⟨469, true, (349199/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨13, true, (387683/1000000)⟩, ⟨589, true, (81433/250000)⟩, ⟨489, true, (353191/1000000)⟩, ⟨89, true, (288199/500000)⟩, ⟨379, true, (32911/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 30, 31, 34, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 55, 57, 71, 72, 73, 77, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 97, [42, 40, 26, 82, 80, 0, 60], ⟨146, true, (109433/500000)⟩⟩, ⟨.polynomial 29, [33, 65, 35, 82, 26, 72, 60], ⟨257, true, (2539/20000)⟩⟩, ⟨.polynomial 88, [32, 66, 46, 83, 47, 73, 61], ⟨578, true, (141839/1000000)⟩⟩, ⟨.polynomial 79, [23, 76, 30, 43, 78, 12, 51], ⟨689, true, (24863/125000)⟩⟩, ⟨.polynomial 102, [35, 15, 20, 50, 46, 71, 52], ⟨79, true, (41271/250000)⟩⟩, ⟨.polynomial 33, [38, 67, 32, 69, 27, 16, 55], ⟨379, true, (65871/500000)⟩⟩, ⟨.polynomial 103, [34, 2, 82, 50, 83, 49, 59], ⟨456, true, (147551/1000000)⟩⟩, ⟨.polynomial 106, [12, 89, 84], ⟨24, true, (19177/62500)⟩⟩]
def state59 : List Endpoint := [⟨24, true, (19177/62500)⟩, ⟨456, true, (147551/1000000)⟩, ⟨379, true, (65871/500000)⟩, ⟨79, true, (41271/250000)⟩, ⟨689, true, (24863/125000)⟩, ⟨578, true, (141839/1000000)⟩, ⟨257, true, (2539/20000)⟩, ⟨146, true, (109433/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 34, [31, 90, 8], ⟨34, true, (98177/250000)⟩⟩, ⟨.polynomial 35, [17, 4, 76], ⟨49, true, (94193/200000)⟩⟩, ⟨.polynomial 36, [91, 24, 76], ⟨15, true, (390257/1000000)⟩⟩, ⟨.polynomial 38, [92, 6, 75], ⟨59, true, (87771/250000)⟩⟩, ⟨.polynomial 98, [27, 91, 75], ⟨18, true, (191727/500000)⟩⟩, ⟨.polynomial 81, [92, 15, 9], ⟨89, true, (36463/62500)⟩⟩, ⟨.polynomial 40, [91, 90, 7], ⟨245, true, (333551/1000000)⟩⟩, ⟨.polynomial 42, [13, 28, 79], ⟨259, true, (39397/100000)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (39397/100000)⟩, ⟨245, true, (333551/1000000)⟩, ⟨89, true, (36463/62500)⟩, ⟨18, true, (191727/500000)⟩, ⟨59, true, (87771/250000)⟩, ⟨15, true, (390257/1000000)⟩, ⟨49, true, (94193/200000)⟩, ⟨34, true, (98177/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [16, 90, 15], ⟨134, true, (236459/500000)⟩⟩, ⟨.polynomial 45, [91, 90, 26], ⟨139, true, (170553/500000)⟩⟩, ⟨.polynomial 90, [86, 85, 29], ⟨149, true, (285719/1000000)⟩⟩, ⟨.polynomial 46, [31, 86, 81], ⟨489, true, (354361/1000000)⟩⟩, ⟨.polynomial 48, [17, 84, 82], ⟨589, true, (327839/1000000)⟩⟩, ⟨.polynomial 53, [10], ⟨13, true, (390257/1000000)⟩⟩, ⟨.polynomial 54, [5], ⟨145, false, (263541/500000)⟩⟩, ⟨.polynomial 55, [40], ⟨135, false, (174083/200000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (174083/200000)⟩, ⟨145, false, (263541/500000)⟩, ⟨13, true, (390257/1000000)⟩, ⟨589, true, (327839/1000000)⟩, ⟨489, true, (354361/1000000)⟩, ⟨149, true, (285719/1000000)⟩, ⟨139, true, (170553/500000)⟩, ⟨134, true, (236459/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 55, [57], ⟨345, false, (8931/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 25, 107, 48, 14, 58, 97], ⟨156, true, (35069/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [50, 26, 108, 49, 107, 44, 97], ⟨567, true, (51197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [51, 27, 109, 50, 41, 63, 95], ⟨167, true, (145969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 101, 30, 51, 58, 103, 8], ⟨468, true, (33079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 102, 31, 52, 67, 66, 91], ⟨678, true, (36947/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 96, 44, 111, 35, 106, 37], ⟨267, true, (111221/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [89, 97, 45, 112, 22, 48, 14], ⟨347, true, (215041/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (215041/1000000)⟩, ⟨267, true, (111221/1000000)⟩, ⟨678, true, (36947/250000)⟩, ⟨468, true, (33079/200000)⟩, ⟨167, true, (145969/1000000)⟩, ⟨567, true, (51197/500000)⟩, ⟨156, true, (35069/100000)⟩, ⟨345, false, (8931/31250)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [90, 98, 46, 113, 10, 8], ⟨137, false, (570121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [90, 97, 28, 114, 25, 18, 67], ⟨247, true, (185913/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [91, 98, 29, 115, 116, 27, 74], ⟨467, true, (71373/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [82, 5, 114, 38, 120, 64, 113], ⟨236, true, (124247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [91, 103, 49, 2, 91], ⟨279, false, (411669/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [91, 100, 43, 44, 71, 18, 17], ⟨469, true, (5468/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [92, 101, 44, 45, 51, 49, 100], ⟨679, true, (3217/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [92, 35, 40, 45, 24, 109, 108], ⟨456, true, (36897/250000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (36897/250000)⟩, ⟨679, true, (3217/31250)⟩, ⟨469, true, (5468/15625)⟩, ⟨279, false, (411669/1000000)⟩, ⟨236, true, (124247/1000000)⟩, ⟨467, true, (71373/500000)⟩, ⟨247, true, (185913/500000)⟩, ⟨137, false, (570121/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨456, true, (36897/250000)⟩, ⟨679, true, (3217/31250)⟩, ⟨469, true, (5468/15625)⟩, ⟨279, false, (411669/1000000)⟩, ⟨236, true, (124247/1000000)⟩, ⟨467, true, (71373/500000)⟩, ⟨247, true, (185913/500000)⟩, ⟨137, false, (570121/1000000)⟩, ⟨347, true, (215041/1000000)⟩, ⟨267, true, (111221/1000000)⟩, ⟨678, true, (36947/250000)⟩, ⟨468, true, (33079/200000)⟩, ⟨167, true, (145969/1000000)⟩, ⟨567, true, (51197/500000)⟩, ⟨156, true, (35069/100000)⟩, ⟨345, false, (8931/31250)⟩, ⟨135, false, (174083/200000)⟩, ⟨145, false, (263541/500000)⟩, ⟨13, true, (390257/1000000)⟩, ⟨589, true, (327839/1000000)⟩, ⟨489, true, (354361/1000000)⟩, ⟨149, true, (285719/1000000)⟩, ⟨139, true, (170553/500000)⟩, ⟨134, true, (236459/500000)⟩, ⟨259, true, (39397/100000)⟩, ⟨89, true, (36463/62500)⟩, ⟨18, true, (191727/500000)⟩, ⟨59, true, (87771/250000)⟩, ⟨15, true, (390257/1000000)⟩, ⟨49, true, (94193/200000)⟩, ⟨34, true, (98177/250000)⟩, ⟨24, true, (19177/62500)⟩, ⟨379, true, (65871/500000)⟩, ⟨578, true, (141839/1000000)⟩, ⟨346, true, (40263/250000)⟩, ⟨269, true, (161311/1000000)⟩, ⟨56, true, (25051/125000)⟩, ⟨26, true, (1888/15625)⟩, ⟨268, true, (1847/15625)⟩, ⟨129, true, (30023/250000)⟩, ⟨179, true, (99719/1000000)⟩, ⟨478, true, (168361/1000000)⟩, ⟨14, true, (13357/40000)⟩, ⟨345, true, (25917/200000)⟩, ⟨357, true, (43819/250000)⟩, ⟨248, true, (154623/1000000)⟩, ⟨389, true, (226959/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨48, true, (175149/500000)⟩, ⟨135, true, (22319/31250)⟩, ⟨367, true, (104979/1000000)⟩, ⟨137, true, (72849/200000)⟩, ⟨37, true, (206481/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 37, 40, 41, 44, 45, 46, 50, 51, 52, 56, 57, 58, 59, 61, 67, 70, 73, 75, 76, 79, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [16, 73, 51, 44, 18, 28], ⟨17, true, (205009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 74, 52, 45, 16, 56], ⟨347, false, (230921/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 14, 52, 82, 20, 54], ⟨36, true, (139223/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 15, 53, 83, 52, 47], ⟨356, true, (160101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 77, 79, 81, 34, 93, 22], ⟨37, true, (51911/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 45, 79, 80, 53, 31, 30], ⟨78, true, (9931/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [65, 46, 80, 81, 87, 53, 52], ⟨378, true, (1533/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [65, 76, 81, 48, 41, 60, 86], ⟨367, true, (105029/1000000)⟩⟩]
def state64 : List Endpoint := [⟨367, true, (105029/1000000)⟩, ⟨378, true, (1533/10000)⟩, ⟨78, true, (9931/25000)⟩, ⟨37, true, (51911/125000)⟩, ⟨356, true, (160101/1000000)⟩, ⟨36, true, (139223/1000000)⟩, ⟨347, false, (230921/500000)⟩, ⟨17, true, (205009/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 77, 79, 41, 57, 55, 30], ⟨137, true, (14597/40000)⟩⟩, ⟨.polynomial 56, [18, 10], ⟨249, true, (144203/200000)⟩⟩, ⟨.polynomial 57, [2, 23], ⟨135, true, (714273/1000000)⟩⟩, ⟨.polynomial 99, [8, 99, 45], ⟨34, true, (15731/40000)⟩⟩, ⟨.polynomial 59, [100, 97, 23], ⟨48, true, (70279/200000)⟩⟩, ⟨.polynomial 60, [100, 12, 86], ⟨15, true, (391009/1000000)⟩⟩, ⟨.polynomial 91, [18, 96, 10], ⟨235, true, (94337/250000)⟩⟩, ⟨.polynomial 83, [19, 24, 7], ⟨237, true, (340497/1000000)⟩⟩]
def state65 : List Endpoint := [⟨237, true, (340497/1000000)⟩, ⟨235, true, (94337/250000)⟩, ⟨15, true, (391009/1000000)⟩, ⟨48, true, (70279/200000)⟩, ⟨34, true, (15731/40000)⟩, ⟨135, true, (714273/1000000)⟩, ⟨249, true, (144203/200000)⟩, ⟨137, true, (14597/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [20, 51, 95], ⟨239, true, (189279/500000)⟩⟩, ⟨.polynomial 63, [100, 99, 17], ⟨245, true, (83397/250000)⟩⟩, ⟨.polynomial 92, [27, 56, 28], ⟨278, true, (377217/1000000)⟩⟩, ⟨.polynomial 0, [27, 51, 93], ⟨349, true, (439783/1000000)⟩⟩, ⟨.polynomial 93, [33, 91, 21], ⟨569, true, (149169/500000)⟩⟩, ⟨.polynomial 3, [52, 60, 111, 11, 84], ⟨29, true, (118543/1000000)⟩⟩, ⟨.polynomial 4, [106, 12, 5, 67, 82], ⟨234, true, (35821/250000)⟩⟩, ⟨.polynomial 6, [114, 12, 41, 8, 91], ⟨123, true, (1219/5000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (1219/5000)⟩, ⟨234, true, (35821/250000)⟩, ⟨29, true, (118543/1000000)⟩, ⟨569, true, (149169/500000)⟩, ⟨349, true, (439783/1000000)⟩, ⟨278, true, (377217/1000000)⟩, ⟨245, true, (83397/250000)⟩, ⟨239, true, (189279/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 84, [92, 79, 42, 67, 13], ⟨34, false, (203487/250000)⟩⟩, ⟨.polynomial 85, [43, 17, 20, 105, 32], ⟨36, true, (139637/1000000)⟩⟩, ⟨.polynomial 7, [69, 73, 107, 15, 81], ⟨358, true, (36561/250000)⟩⟩, ⟨.polynomial 8, [108, 49, 7, 74, 82], ⟨389, true, (56911/250000)⟩⟩, ⟨.polynomial 104, [70, 48, 15, 49, 94], ⟨148, true, (260647/1000000)⟩⟩, ⟨.polynomial 69, [6, 105, 11, 110, 44], ⟨248, true, (155179/1000000)⟩⟩, ⟨.polynomial 11, [119, 108, 16, 73, 46], ⟨45, true, (227991/1000000)⟩⟩, ⟨.polynomial 12, [120, 104, 118, 20, 96], ⟨357, true, (35057/200000)⟩⟩]
def state67 : List Endpoint := [⟨357, true, (35057/200000)⟩, ⟨45, true, (227991/1000000)⟩, ⟨248, true, (155179/1000000)⟩, ⟨148, true, (260647/1000000)⟩, ⟨389, true, (56911/250000)⟩, ⟨358, true, (36561/250000)⟩, ⟨36, true, (139637/1000000)⟩, ⟨34, false, (203487/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨357, true, (35057/200000)⟩, ⟨45, true, (227991/1000000)⟩, ⟨248, true, (155179/1000000)⟩, ⟨148, true, (260647/1000000)⟩, ⟨389, true, (56911/250000)⟩, ⟨358, true, (36561/250000)⟩, ⟨36, true, (139637/1000000)⟩, ⟨34, false, (203487/250000)⟩, ⟨123, true, (1219/5000)⟩, ⟨29, true, (118543/1000000)⟩, ⟨569, true, (149169/500000)⟩, ⟨278, true, (377217/1000000)⟩, ⟨245, true, (83397/250000)⟩, ⟨237, true, (340497/1000000)⟩, ⟨15, true, (391009/1000000)⟩, ⟨48, true, (70279/200000)⟩, ⟨34, true, (15731/40000)⟩, ⟨135, true, (714273/1000000)⟩, ⟨249, true, (144203/200000)⟩, ⟨137, true, (14597/40000)⟩, ⟨367, true, (105029/1000000)⟩, ⟨378, true, (1533/10000)⟩, ⟨78, true, (9931/25000)⟩, ⟨37, true, (51911/125000)⟩, ⟨347, false, (230921/500000)⟩, ⟨456, true, (36897/250000)⟩, ⟨469, true, (5468/15625)⟩, ⟨279, false, (411669/1000000)⟩, ⟨236, true, (124247/1000000)⟩, ⟨467, true, (71373/500000)⟩, ⟨247, true, (185913/500000)⟩, ⟨156, true, (35069/100000)⟩, ⟨345, false, (8931/31250)⟩, ⟨135, false, (174083/200000)⟩, ⟨13, true, (390257/1000000)⟩, ⟨589, true, (327839/1000000)⟩, ⟨489, true, (354361/1000000)⟩, ⟨149, true, (285719/1000000)⟩, ⟨139, true, (170553/500000)⟩, ⟨134, true, (236459/500000)⟩, ⟨259, true, (39397/100000)⟩, ⟨89, true, (36463/62500)⟩, ⟨59, true, (87771/250000)⟩, ⟨49, true, (94193/200000)⟩, ⟨24, true, (19177/62500)⟩, ⟨379, true, (65871/500000)⟩, ⟨56, true, (25051/125000)⟩, ⟨26, true, (1888/15625)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 34, 35, 36, 37, 38, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 63, 64, 68, 69, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [17, 72, 5, 74, 53], ⟨345, true, (129599/1000000)⟩⟩, ⟨.polynomial 100, [35, 75, 15, 40, 34], ⟨14, true, (5274/15625)⟩⟩, ⟨.polynomial 94, [36, 33, 16, 78, 35], ⟨16, true, (49753/250000)⟩⟩, ⟨.polynomial 72, [37, 72, 17, 22, 36], ⟨17, true, (205629/1000000)⟩⟩, ⟨.polynomial 86, [17, 74, 34, 49, 28], ⟨279, true, (174629/1000000)⟩⟩, ⟨.polynomial 95, [35, 70, 16, 75, 32], ⟨478, true, (2644/15625)⟩⟩, ⟨.polynomial 87, [25, 76, 51, 77, 30], ⟨179, true, (25003/250000)⟩⟩, ⟨.polynomial 15, [16, 44, 89, 25, 69], ⟨129, true, (24053/200000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (24053/200000)⟩, ⟨179, true, (25003/250000)⟩, ⟨478, true, (2644/15625)⟩, ⟨279, true, (174629/1000000)⟩, ⟨17, true, (205629/1000000)⟩, ⟨16, true, (49753/250000)⟩, ⟨14, true, (5274/15625)⟩, ⟨345, true, (129599/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 101, [84, 50, 83, 22, 46, 54, 72], ⟨169, true, (39183/250000)⟩⟩, ⟨.polynomial 18, [8, 5, 83, 32, 48, 92, 42], ⟨47, true, (214261/1000000)⟩⟩, ⟨.polynomial 20, [27, 57, 24, 38, 44, 88, 74], ⟨126, true, (195303/1000000)⟩⟩, ⟨.polynomial 74, [83, 39, 16, 90, 88, 89, 43], ⟨268, true, (29571/250000)⟩⟩, ⟨.polynomial 105, [56, 88, 91, 46, 96, 20, 63], ⟨26, true, (60681/500000)⟩⟩, ⟨.polynomial 75, [14, 89, 38, 47, 97, 30, 64], ⟨56, true, (8057/40000)⟩⟩, ⟨.polynomial 76, [98, 33, 43, 48, 4, 90, 65], ⟨67, true, (37993/250000)⟩⟩, ⟨.polynomial 77, [99, 53, 41, 49, 58, 91, 66], ⟨69, true, (147083/500000)⟩⟩]
def state69 : List Endpoint := [⟨69, true, (147083/500000)⟩, ⟨67, true, (37993/250000)⟩, ⟨56, true, (8057/40000)⟩, ⟨26, true, (60681/500000)⟩, ⟨268, true, (29571/250000)⟩, ⟨126, true, (195303/1000000)⟩, ⟨47, true, (214261/1000000)⟩, ⟨169, true, (39183/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 96, [94, 54, 26, 24, 56, 92, 49], ⟨269, true, (81051/500000)⟩⟩, ⟨.polynomial 22, [19, 92, 53, 45, 35, 66, 73], ⟨346, true, (161361/1000000)⟩⟩, ⟨.polynomial 97, [52, 44, 56, 102, 100, 0, 81], ⟨146, true, (4411/20000)⟩⟩, ⟨.polynomial 29, [63, 86, 37, 102, 28, 92, 81], ⟨257, true, (25409/200000)⟩⟩, ⟨.polynomial 88, [35, 87, 56, 103, 61, 93, 82], ⟨578, true, (35717/250000)⟩⟩, ⟨.polynomial 79, [24, 96, 69, 47, 98, 12, 72], ⟨689, true, (19997/100000)⟩⟩, ⟨.polynomial 102, [38, 15, 20, 67, 56, 92, 73], ⟨79, true, (33313/200000)⟩⟩, ⟨.polynomial 33, [40, 88, 71, 90, 28, 16, 76], ⟨379, true, (32951/250000)⟩⟩]
def state70 : List Endpoint := [⟨379, true, (32951/250000)⟩, ⟨79, true, (33313/200000)⟩, ⟨689, true, (19997/100000)⟩, ⟨578, true, (35717/250000)⟩, ⟨257, true, (25409/200000)⟩, ⟨146, true, (4411/20000)⟩, ⟨346, true, (161361/1000000)⟩, ⟨269, true, (81051/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 103, [36, 2, 102, 60, 103, 59, 80], ⟨456, true, (148491/1000000)⟩⟩, ⟨.polynomial 106, [12, 109, 104], ⟨24, true, (153681/500000)⟩⟩, ⟨.polynomial 34, [32, 110, 8], ⟨34, true, (196999/500000)⟩⟩, ⟨.polynomial 35, [17, 4, 97], ⟨49, true, (236913/500000)⟩⟩, ⟨.polynomial 36, [111, 24, 97], ⟨15, true, (391629/1000000)⟩⟩, ⟨.polynomial 38, [112, 6, 96], ⟨59, true, (70513/200000)⟩⟩, ⟨.polynomial 98, [27, 111, 96], ⟨18, true, (96253/250000)⟩⟩, ⟨.polynomial 81, [112, 15, 9], ⟨89, true, (9174/15625)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (9174/15625)⟩, ⟨18, true, (96253/250000)⟩, ⟨59, true, (70513/200000)⟩, ⟨15, true, (391629/1000000)⟩, ⟨49, true, (236913/500000)⟩, ⟨34, true, (196999/500000)⟩, ⟨24, true, (153681/500000)⟩, ⟨456, true, (148491/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨89, true, (9174/15625)⟩, ⟨18, true, (96253/250000)⟩, ⟨59, true, (70513/200000)⟩, ⟨15, true, (391629/1000000)⟩, ⟨49, true, (236913/500000)⟩, ⟨34, true, (196999/500000)⟩, ⟨24, true, (153681/500000)⟩, ⟨456, true, (148491/1000000)⟩, ⟨379, true, (32951/250000)⟩, ⟨79, true, (33313/200000)⟩, ⟨578, true, (35717/250000)⟩, ⟨257, true, (25409/200000)⟩, ⟨146, true, (4411/20000)⟩, ⟨346, true, (161361/1000000)⟩, ⟨269, true, (81051/500000)⟩, ⟨69, true, (147083/500000)⟩, ⟨67, true, (37993/250000)⟩, ⟨56, true, (8057/40000)⟩, ⟨26, true, (60681/500000)⟩, ⟨268, true, (29571/250000)⟩, ⟨126, true, (195303/1000000)⟩, ⟨169, true, (39183/250000)⟩, ⟨129, true, (24053/200000)⟩, ⟨179, true, (25003/250000)⟩, ⟨478, true, (2644/15625)⟩, ⟨279, true, (174629/1000000)⟩, ⟨17, true, (205629/1000000)⟩, ⟨14, true, (5274/15625)⟩, ⟨345, true, (129599/1000000)⟩, ⟨357, true, (35057/200000)⟩, ⟨248, true, (155179/1000000)⟩, ⟨389, true, (56911/250000)⟩, ⟨36, true, (139637/1000000)⟩, ⟨34, false, (203487/250000)⟩, ⟨237, true, (340497/1000000)⟩, ⟨48, true, (70279/200000)⟩, ⟨135, true, (714273/1000000)⟩, ⟨249, true, (144203/200000)⟩, ⟨137, true, (14597/40000)⟩, ⟨367, true, (105029/1000000)⟩, ⟨378, true, (1533/10000)⟩, ⟨78, true, (9931/25000)⟩, ⟨37, true, (51911/125000)⟩, ⟨469, true, (5468/15625)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 36, 38, 39, 45, 47, 49, 50, 51, 52, 53, 54, 55, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 40, [75, 74, 7], ⟨245, true, (334491/1000000)⟩⟩, ⟨.polynomial 42, [12, 26, 64], ⟨259, true, (197337/500000)⟩⟩, ⟨.polynomial 89, [15, 74, 14], ⟨134, true, (474911/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 24], ⟨139, true, (85683/250000)⟩⟩, ⟨.polynomial 90, [71, 70, 27], ⟨149, true, (71503/250000)⟩⟩, ⟨.polynomial 46, [29, 71, 66], ⟨489, true, (22201/62500)⟩⟩, ⟨.polynomial 48, [16, 69, 67], ⟨589, true, (82217/250000)⟩⟩, ⟨.polynomial 53, [10], ⟨13, true, (391629/1000000)⟩⟩]
def state72 : List Endpoint := [⟨13, true, (391629/1000000)⟩, ⟨589, true, (82217/250000)⟩, ⟨489, true, (22201/62500)⟩, ⟨149, true, (71503/250000)⟩, ⟨139, true, (85683/250000)⟩, ⟨134, true, (474911/1000000)⟩, ⟨259, true, (197337/500000)⟩, ⟨245, true, (334491/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 54, [5], ⟨145, false, (525089/1000000)⟩⟩, ⟨.polynomial 55, [37], ⟨135, false, (870401/1000000)⟩⟩, ⟨.polynomial 55, [46], ⟨345, false, (285727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [44, 24, 91, 43, 14, 47, 81], ⟨156, true, (351061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [45, 25, 92, 44, 91, 41, 81], ⟨567, true, (102401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [46, 26, 93, 45, 39, 51, 80], ⟨167, true, (146397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 85, 29, 46, 49, 87, 8], ⟨468, true, (16597/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [74, 86, 30, 47, 56, 55, 76], ⟨678, true, (148387/1000000)⟩⟩]
def state73 : List Endpoint := [⟨678, true, (148387/1000000)⟩, ⟨468, true, (16597/100000)⟩, ⟨167, true, (146397/1000000)⟩, ⟨567, true, (102401/1000000)⟩, ⟨156, true, (351061/1000000)⟩, ⟨345, false, (285727/1000000)⟩, ⟨135, false, (870401/1000000)⟩, ⟨145, false, (525089/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 81, 42, 95, 34, 90, 36], ⟨267, true, (27853/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 82, 43, 96, 22, 45, 14], ⟨347, true, (107757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [75, 83, 44, 97, 10, 8], ⟨137, false, (284959/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 82, 28, 98, 25, 18, 56], ⟨247, true, (372497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 83, 29, 99, 100, 27, 63], ⟨467, true, (35803/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [67, 5, 98, 37, 104, 55, 97], ⟨236, true, (124291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [76, 88, 47, 2, 76], ⟨279, false, (205499/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 85, 42, 43, 60, 18, 17], ⟨469, true, (87613/250000)⟩⟩]
def state74 : List Endpoint := [⟨469, true, (87613/250000)⟩, ⟨279, false, (205499/500000)⟩, ⟨236, true, (124291/1000000)⟩, ⟨467, true, (35803/250000)⟩, ⟨247, true, (372497/1000000)⟩, ⟨137, false, (284959/500000)⟩, ⟨347, true, (107757/500000)⟩, ⟨267, true, (27853/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [77, 86, 43, 44, 49, 47, 85], ⟨679, true, (51527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 90, 63, 54, 17, 28], ⟨17, true, (206039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 91, 64, 55, 15, 73], ⟨347, false, (461471/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 13, 66, 99, 19, 69], ⟨36, true, (139939/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 14, 67, 100, 64, 57], ⟨356, true, (32047/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 94, 96, 98, 34, 110, 21], ⟨37, true, (416497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [81, 53, 96, 97, 65, 31, 30], ⟨78, true, (199441/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [82, 54, 97, 98, 104, 75, 62], ⟨378, true, (153421/1000000)⟩⟩]
def state75 : List Endpoint := [⟨378, true, (153421/1000000)⟩, ⟨78, true, (199441/500000)⟩, ⟨37, true, (416497/1000000)⟩, ⟨356, true, (32047/200000)⟩, ⟨36, true, (139939/1000000)⟩, ⟨347, false, (461471/1000000)⟩, ⟨17, true, (206039/1000000)⟩, ⟨679, true, (51527/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [82, 93, 98, 56, 45, 77, 103], ⟨367, true, (10507/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [81, 94, 96, 43, 69, 77, 29], ⟨137, true, (365329/1000000)⟩⟩, ⟨.polynomial 56, [17, 9], ⟨249, true, (180329/250000)⟩⟩, ⟨.polynomial 57, [2, 22], ⟨135, true, (714321/1000000)⟩⟩, ⟨.polynomial 99, [8, 116, 49], ⟨34, true, (3943/10000)⟩⟩, ⟨.polynomial 59, [117, 114, 22], ⟨48, true, (35197/100000)⟩⟩, ⟨.polynomial 60, [117, 12, 103], ⟨15, true, (392039/1000000)⟩⟩, ⟨.polynomial 91, [17, 113, 10], ⟨235, true, (188763/500000)⟩⟩]
def state76 : List Endpoint := [⟨235, true, (188763/500000)⟩, ⟨15, true, (392039/1000000)⟩, ⟨48, true, (35197/100000)⟩, ⟨34, true, (3943/10000)⟩, ⟨135, true, (714321/1000000)⟩, ⟨249, true, (180329/250000)⟩, ⟨137, true, (365329/1000000)⟩, ⟨367, true, (10507/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨235, true, (188763/500000)⟩, ⟨15, true, (392039/1000000)⟩, ⟨48, true, (35197/100000)⟩, ⟨34, true, (3943/10000)⟩, ⟨135, true, (714321/1000000)⟩, ⟨249, true, (180329/250000)⟩, ⟨137, true, (365329/1000000)⟩, ⟨367, true, (10507/100000)⟩, ⟨378, true, (153421/1000000)⟩, ⟨78, true, (199441/500000)⟩, ⟨37, true, (416497/1000000)⟩, ⟨347, false, (461471/1000000)⟩, ⟨679, true, (51527/500000)⟩, ⟨469, true, (87613/250000)⟩, ⟨279, false, (205499/500000)⟩, ⟨236, true, (124291/1000000)⟩, ⟨467, true, (35803/250000)⟩, ⟨247, true, (372497/1000000)⟩, ⟨137, false, (284959/500000)⟩, ⟨347, true, (107757/500000)⟩, ⟨267, true, (27853/250000)⟩, ⟨678, true, (148387/1000000)⟩, ⟨567, true, (102401/1000000)⟩, ⟨156, true, (351061/1000000)⟩, ⟨345, false, (285727/1000000)⟩, ⟨135, false, (870401/1000000)⟩, ⟨13, true, (391629/1000000)⟩, ⟨589, true, (82217/250000)⟩, ⟨489, true, (22201/62500)⟩, ⟨149, true, (71503/250000)⟩, ⟨139, true, (85683/250000)⟩, ⟨134, true, (474911/1000000)⟩, ⟨259, true, (197337/500000)⟩, ⟨245, true, (334491/1000000)⟩, ⟨89, true, (9174/15625)⟩, ⟨59, true, (70513/200000)⟩, ⟨49, true, (236913/500000)⟩, ⟨24, true, (153681/500000)⟩, ⟨456, true, (148491/1000000)⟩, ⟨379, true, (32951/250000)⟩, ⟨269, true, (81051/500000)⟩, ⟨56, true, (8057/40000)⟩, ⟨26, true, (60681/500000)⟩, ⟨268, true, (29571/250000)⟩, ⟨129, true, (24053/200000)⟩, ⟨14, true, (5274/15625)⟩, ⟨345, true, (129599/1000000)⟩, ⟨248, true, (155179/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 46, 47, 48, 54, 57, 58, 59, 62, 67, 68, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [15, 20, 7], ⟨237, true, (340773/1000000)⟩⟩, ⟨.polynomial 62, [16, 41, 76], ⟨239, true, (379393/1000000)⟩⟩, ⟨.polynomial 92, [22, 45, 23], ⟨278, true, (378083/1000000)⟩⟩, ⟨.polynomial 0, [22, 42, 73], ⟨349, true, (220159/500000)⟩⟩, ⟨.polynomial 93, [26, 71, 16], ⟨569, true, (59691/200000)⟩⟩, ⟨.polynomial 3, [42, 49, 91, 10, 64], ⟨29, true, (29677/250000)⟩⟩, ⟨.polynomial 4, [86, 11, 4, 53, 62], ⟨234, true, (17963/125000)⟩⟩, ⟨.polynomial 6, [94, 11, 33, 7, 71], ⟨123, true, (61119/250000)⟩⟩]
def state77 : List Endpoint := [⟨123, true, (61119/250000)⟩, ⟨234, true, (17963/125000)⟩, ⟨29, true, (29677/250000)⟩, ⟨569, true, (59691/200000)⟩, ⟨349, true, (220159/500000)⟩, ⟨278, true, (378083/1000000)⟩, ⟨239, true, (379393/1000000)⟩, ⟨237, true, (340773/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 84, [72, 59, 34, 54, 12], ⟨34, false, (813637/1000000)⟩⟩, ⟨.polynomial 85, [35, 16, 19, 85, 27], ⟨36, true, (28033/200000)⟩⟩, ⟨.polynomial 7, [56, 58, 87, 14, 61], ⟨358, true, (9141/62500)⟩⟩, ⟨.polynomial 8, [88, 41, 7, 59, 62], ⟨389, true, (228077/1000000)⟩⟩, ⟨.polynomial 104, [57, 40, 14, 41, 74], ⟨148, true, (131417/500000)⟩⟩, ⟨.polynomial 69, [6, 85, 46, 90, 37], ⟨248, true, (31129/200000)⟩⟩, ⟨.polynomial 11, [99, 88, 15, 60, 39], ⟨45, true, (114077/500000)⟩⟩, ⟨.polynomial 12, [100, 84, 98, 19, 76], ⟨357, true, (43823/250000)⟩⟩]
def state78 : List Endpoint := [⟨357, true, (43823/250000)⟩, ⟨45, true, (114077/500000)⟩, ⟨248, true, (31129/200000)⟩, ⟨148, true, (131417/500000)⟩, ⟨389, true, (228077/1000000)⟩, ⟨358, true, (9141/62500)⟩, ⟨36, true, (28033/200000)⟩, ⟨34, false, (813637/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 71, [20, 88, 5, 90, 69], ⟨345, true, (16201/125000)⟩⟩, ⟨.polynomial 100, [43, 91, 18, 48, 42], ⟨14, true, (339439/1000000)⟩⟩, ⟨.polynomial 94, [44, 41, 19, 94, 43], ⟨16, true, (39969/200000)⟩⟩, ⟨.polynomial 72, [45, 88, 20, 25, 44], ⟨17, true, (206393/1000000)⟩⟩, ⟨.polynomial 86, [19, 90, 37, 59, 31], ⟨279, true, (175067/1000000)⟩⟩, ⟨.polynomial 95, [38, 86, 18, 91, 35], ⟨478, true, (2123/12500)⟩⟩, ⟨.polynomial 87, [28, 92, 61, 93, 33], ⟨179, true, (50093/500000)⟩⟩, ⟨.polynomial 15, [17, 52, 105, 28, 85], ⟨129, true, (30099/250000)⟩⟩]
def state79 : List Endpoint := [⟨129, true, (30099/250000)⟩, ⟨179, true, (50093/500000)⟩, ⟨478, true, (2123/12500)⟩, ⟨279, true, (175067/1000000)⟩, ⟨17, true, (206393/1000000)⟩, ⟨16, true, (39969/200000)⟩, ⟨14, true, (339439/1000000)⟩, ⟨345, true, (16201/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 101, [100, 59, 99, 25, 54, 65, 88], ⟨169, true, (19721/125000)⟩⟩, ⟨.polynomial 18, [8, 5, 99, 35, 56, 108, 50], ⟨47, true, (10749/50000)⟩⟩, ⟨.polynomial 20, [30, 68, 27, 41, 52, 104, 90], ⟨126, true, (196053/1000000)⟩⟩, ⟨.polynomial 74, [99, 42, 16, 106, 104, 105, 51], ⟨268, true, (118329/1000000)⟩⟩, ⟨.polynomial 105, [65, 104, 107, 54, 112, 20, 79], ⟨26, true, (24339/200000)⟩⟩, ⟨.polynomial 75, [14, 105, 67, 55, 113, 33, 80], ⟨56, true, (12639/62500)⟩⟩, ⟨.polynomial 76, [114, 36, 46, 56, 4, 106, 81], ⟨67, true, (152641/1000000)⟩⟩, ⟨.polynomial 77, [115, 61, 44, 57, 67, 107, 82], ⟨69, true, (147841/500000)⟩⟩]
def state80 : List Endpoint := [⟨69, true, (147841/500000)⟩, ⟨67, true, (152641/1000000)⟩, ⟨56, true, (12639/62500)⟩, ⟨26, true, (24339/200000)⟩, ⟨268, true, (118329/1000000)⟩, ⟨126, true, (196053/1000000)⟩, ⟨47, true, (10749/50000)⟩, ⟨169, true, (19721/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨69, true, (147841/500000)⟩, ⟨67, true, (152641/1000000)⟩, ⟨56, true, (12639/62500)⟩, ⟨26, true, (24339/200000)⟩, ⟨268, true, (118329/1000000)⟩, ⟨126, true, (196053/1000000)⟩, ⟨47, true, (10749/50000)⟩, ⟨169, true, (19721/125000)⟩, ⟨129, true, (30099/250000)⟩, ⟨179, true, (50093/500000)⟩, ⟨478, true, (2123/12500)⟩, ⟨279, true, (175067/1000000)⟩, ⟨17, true, (206393/1000000)⟩, ⟨16, true, (39969/200000)⟩, ⟨14, true, (339439/1000000)⟩, ⟨345, true, (16201/125000)⟩, ⟨357, true, (43823/250000)⟩, ⟨248, true, (31129/200000)⟩, ⟨148, true, (131417/500000)⟩, ⟨389, true, (228077/1000000)⟩, ⟨358, true, (9141/62500)⟩, ⟨36, true, (28033/200000)⟩, ⟨34, false, (813637/1000000)⟩, ⟨123, true, (61119/250000)⟩, ⟨29, true, (29677/250000)⟩, ⟨569, true, (59691/200000)⟩, ⟨237, true, (340773/1000000)⟩, ⟨48, true, (35197/100000)⟩, ⟨34, true, (3943/10000)⟩, ⟨135, true, (714321/1000000)⟩, ⟨249, true, (180329/250000)⟩, ⟨137, true, (365329/1000000)⟩, ⟨367, true, (10507/100000)⟩, ⟨378, true, (153421/1000000)⟩, ⟨78, true, (199441/500000)⟩, ⟨37, true, (416497/1000000)⟩, ⟨469, true, (87613/250000)⟩, ⟨236, true, (124291/1000000)⟩, ⟨135, false, (870401/1000000)⟩, ⟨13, true, (391629/1000000)⟩, ⟨589, true, (82217/250000)⟩, ⟨489, true, (22201/62500)⟩, ⟨139, true, (85683/250000)⟩, ⟨259, true, (197337/500000)⟩, ⟨245, true, (334491/1000000)⟩, ⟨89, true, (9174/15625)⟩, ⟨24, true, (153681/500000)⟩, ⟨379, true, (32951/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 57, 58, 59, 60, 62, 64, 65, 66, 69, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 96, [78, 42, 25, 23, 43, 76, 38], ⟨269, true, (162619/1000000)⟩⟩, ⟨.polynomial 22, [18, 76, 42, 38, 31, 50, 57], ⟨346, true, (161589/1000000)⟩⟩, ⟨.polynomial 97, [41, 38, 44, 86, 84, 0, 65], ⟨146, true, (221571/1000000)⟩⟩, ⟨.polynomial 29, [49, 70, 33, 86, 27, 76, 65], ⟨257, true, (25431/200000)⟩⟩, ⟨.polynomial 88, [31, 71, 45, 87, 49, 77, 66], ⟨578, true, (143439/1000000)⟩⟩, ⟨.polynomial 79, [23, 80, 53, 41, 82, 12, 56], ⟨689, true, (40119/200000)⟩⟩, ⟨.polynomial 102, [34, 15, 20, 53, 45, 76, 57], ⟨79, true, (41839/250000)⟩⟩, ⟨.polynomial 33, [36, 72, 55, 74, 27, 16, 60], ⟨379, true, (131841/1000000)⟩⟩]
def state81 : List Endpoint := [⟨379, true, (131841/1000000)⟩, ⟨79, true, (41839/250000)⟩, ⟨689, true, (40119/200000)⟩, ⟨578, true, (143439/1000000)⟩, ⟨257, true, (25431/200000)⟩, ⟨146, true, (221571/1000000)⟩, ⟨346, true, (161589/1000000)⟩, ⟨269, true, (162619/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 103, [52, 2, 86, 49, 87, 48, 64], ⟨456, true, (9321/62500)⟩⟩, ⟨.polynomial 106, [12, 93, 88], ⟨24, true, (61539/200000)⟩⟩, ⟨.polynomial 34, [31, 94, 8], ⟨34, true, (197377/500000)⟩⟩, ⟨.polynomial 35, [17, 4, 81], ⟨49, true, (59417/125000)⟩⟩, ⟨.polynomial 36, [95, 24, 81], ⟨15, true, (392393/1000000)⟩⟩, ⟨.polynomial 38, [96, 6, 80], ⟨59, true, (88339/250000)⟩⟩, ⟨.polynomial 98, [27, 95, 80], ⟨18, true, (77169/200000)⟩⟩, ⟨.polynomial 81, [96, 15, 9], ⟨89, true, (589277/1000000)⟩⟩]
def state82 : List Endpoint := [⟨89, true, (589277/1000000)⟩, ⟨18, true, (77169/200000)⟩, ⟨59, true, (88339/250000)⟩, ⟨15, true, (392393/1000000)⟩, ⟨49, true, (59417/125000)⟩, ⟨34, true, (197377/500000)⟩, ⟨24, true, (61539/200000)⟩, ⟨456, true, (9321/62500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 40, [95, 94, 7], ⟨245, true, (10473/31250)⟩⟩, ⟨.polynomial 42, [13, 28, 84], ⟨259, true, (197611/500000)⟩⟩, ⟨.polynomial 89, [16, 94, 15], ⟨134, true, (1488/3125)⟩⟩, ⟨.polynomial 45, [95, 94, 26], ⟨139, true, (42971/125000)⟩⟩, ⟨.polynomial 90, [91, 90, 29], ⟨149, true, (143093/500000)⟩⟩, ⟨.polynomial 46, [31, 91, 86], ⟨489, true, (1112/3125)⟩⟩, ⟨.polynomial 48, [17, 89, 87], ⟨589, true, (329439/1000000)⟩⟩, ⟨.polynomial 53, [10], ⟨13, true, (392393/1000000)⟩⟩]
def state83 : List Endpoint := [⟨13, true, (392393/1000000)⟩, ⟨589, true, (329439/1000000)⟩, ⟨489, true, (1112/3125)⟩, ⟨149, true, (143093/500000)⟩, ⟨139, true, (42971/125000)⟩, ⟨134, true, (1488/3125)⟩, ⟨259, true, (197611/500000)⟩, ⟨245, true, (10473/31250)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 54, [5], ⟨145, false, (1637/3125)⟩⟩, ⟨.polynomial 55, [40], ⟨135, false, (108799/125000)⟩⟩, ⟨.polynomial 55, [55], ⟨345, false, (285679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 25, 111, 48, 110, 43, 100], ⟨567, true, (51203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 26, 112, 49, 40, 59, 99], ⟨167, true, (146647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 104, 29, 50, 56, 106, 7], ⟨468, true, (83153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 105, 30, 51, 64, 63, 95], ⟨678, true, (148723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 100, 43, 114, 34, 109, 36], ⟨267, true, (27891/250000)⟩⟩]
def state84 : List Endpoint := [⟨267, true, (27891/250000)⟩, ⟨678, true, (148723/1000000)⟩, ⟨468, true, (83153/500000)⟩, ⟨167, true, (146647/1000000)⟩, ⟨567, true, (51203/500000)⟩, ⟨345, false, (285679/1000000)⟩, ⟨135, false, (108799/125000)⟩, ⟨145, false, (1637/3125)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [93, 101, 44, 115, 8, 6], ⟨137, false, (142451/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [93, 100, 26, 116, 23, 16, 63], ⟨247, true, (372937/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [94, 101, 27, 117, 118, 25, 70], ⟨467, true, (17939/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [85, 4, 116, 36, 122, 61, 115], ⟨236, true, (62163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [94, 106, 47, 2, 94], ⟨279, false, (205279/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [94, 103, 41, 42, 67, 16, 15], ⟨469, true, (350807/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [95, 104, 42, 43, 49, 47, 103], ⟨679, true, (103127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 108, 70, 55, 15, 26], ⟨17, true, (1653/8000)⟩⟩]
def state85 : List Endpoint := [⟨17, true, (1653/8000)⟩, ⟨679, true, (103127/1000000)⟩, ⟨469, true, (350807/1000000)⟩, ⟨279, false, (205279/500000)⟩, ⟨236, true, (62163/500000)⟩, ⟨467, true, (17939/125000)⟩, ⟨247, true, (372937/1000000)⟩, ⟨137, false, (142451/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨17, true, (1653/8000)⟩, ⟨679, true, (103127/1000000)⟩, ⟨469, true, (350807/1000000)⟩, ⟨279, false, (205279/500000)⟩, ⟨236, true, (62163/500000)⟩, ⟨467, true, (17939/125000)⟩, ⟨247, true, (372937/1000000)⟩, ⟨137, false, (142451/250000)⟩, ⟨267, true, (27891/250000)⟩, ⟨678, true, (148723/1000000)⟩, ⟨468, true, (83153/500000)⟩, ⟨167, true, (146647/1000000)⟩, ⟨567, true, (51203/500000)⟩, ⟨345, false, (285679/1000000)⟩, ⟨135, false, (108799/125000)⟩, ⟨145, false, (1637/3125)⟩, ⟨13, true, (392393/1000000)⟩, ⟨589, true, (329439/1000000)⟩, ⟨489, true, (1112/3125)⟩, ⟨149, true, (143093/500000)⟩, ⟨139, true, (42971/125000)⟩, ⟨134, true, (1488/3125)⟩, ⟨259, true, (197611/500000)⟩, ⟨245, true, (10473/31250)⟩, ⟨89, true, (589277/1000000)⟩, ⟨18, true, (77169/200000)⟩, ⟨59, true, (88339/250000)⟩, ⟨49, true, (59417/125000)⟩, ⟨34, true, (197377/500000)⟩, ⟨24, true, (61539/200000)⟩, ⟨379, true, (131841/1000000)⟩, ⟨578, true, (143439/1000000)⟩, ⟨346, true, (161589/1000000)⟩, ⟨269, true, (162619/1000000)⟩, ⟨56, true, (12639/62500)⟩, ⟨26, true, (24339/200000)⟩, ⟨268, true, (118329/1000000)⟩, ⟨129, true, (30099/250000)⟩, ⟨179, true, (50093/500000)⟩, ⟨478, true, (2123/12500)⟩, ⟨14, true, (339439/1000000)⟩, ⟨345, true, (16201/125000)⟩, ⟨357, true, (43823/250000)⟩, ⟨248, true, (31129/200000)⟩, ⟨389, true, (228077/1000000)⟩, ⟨48, true, (35197/100000)⟩, ⟨135, true, (714321/1000000)⟩, ⟨137, true, (365329/1000000)⟩, ⟨367, true, (10507/100000)⟩, ⟨37, true, (416497/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 38, 39, 42, 43, 44, 48, 49, 50, 54, 55, 56, 57, 59, 67, 69, 71, 72, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 71, 47, 42, 13, 53], ⟨347, false, (230623/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [8, 12, 49, 79, 17, 50], ⟨36, true, (70167/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 13, 50, 80, 48, 44], ⟨356, true, (20041/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 74, 76, 78, 31, 90, 19], ⟨37, true, (417183/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 42, 76, 77, 49, 29, 28], ⟨78, true, (199889/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [62, 43, 77, 78, 84, 55, 49], ⟨378, true, (153497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [62, 73, 78, 45, 38, 57, 83], ⟨367, true, (105101/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 74, 76, 38, 53, 57, 27], ⟨137, true, (73117/200000)⟩⟩]
def state86 : List Endpoint := [⟨137, true, (73117/200000)⟩, ⟨367, true, (105101/1000000)⟩, ⟨378, true, (153497/1000000)⟩, ⟨78, true, (199889/500000)⟩, ⟨37, true, (417183/1000000)⟩, ⟨356, true, (20041/125000)⟩, ⟨36, true, (70167/500000)⟩, ⟨347, false, (230623/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 56, [16, 9], ⟨249, true, (721541/1000000)⟩⟩, ⟨.polynomial 57, [2, 21], ⟨135, true, (714357/1000000)⟩⟩, ⟨.polynomial 99, [8, 96, 42], ⟨34, true, (394923/1000000)⟩⟩, ⟨.polynomial 59, [97, 94, 21], ⟨48, true, (176153/500000)⟩⟩, ⟨.polynomial 60, [97, 12, 83], ⟨15, true, (3141/8000)⟩⟩, ⟨.polynomial 91, [17, 93, 10], ⟨235, true, (188827/500000)⟩⟩, ⟨.polynomial 83, [18, 22, 7], ⟨237, true, (340991/1000000)⟩⟩, ⟨.polynomial 62, [19, 48, 92], ⟨239, true, (75989/200000)⟩⟩]
def state87 : List Endpoint := [⟨239, true, (75989/200000)⟩, ⟨237, true, (340991/1000000)⟩, ⟨235, true, (188827/500000)⟩, ⟨15, true, (3141/8000)⟩, ⟨48, true, (176153/500000)⟩, ⟨34, true, (394923/1000000)⟩, ⟨135, true, (714357/1000000)⟩, ⟨249, true, (721541/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 92, [24, 52, 25], ⟨278, true, (47327/125000)⟩⟩, ⟨.polynomial 93, [29, 86, 18], ⟨569, true, (298533/1000000)⟩⟩, ⟨.polynomial 3, [47, 55, 106, 9, 79], ⟨29, true, (14853/125000)⟩⟩, ⟨.polynomial 4, [101, 10, 3, 62, 77], ⟨234, true, (36007/250000)⟩⟩, ⟨.polynomial 6, [109, 10, 36, 6, 86], ⟨123, true, (122433/500000)⟩⟩, ⟨.polynomial 84, [87, 74, 37, 62, 11], ⟨34, false, (203363/250000)⟩⟩, ⟨.polynomial 85, [38, 15, 18, 100, 29], ⟨36, true, (140467/1000000)⟩⟩, ⟨.polynomial 7, [64, 73, 102, 13, 76], ⟨358, true, (29253/200000)⟩⟩]
def state88 : List Endpoint := [⟨358, true, (29253/200000)⟩, ⟨36, true, (140467/1000000)⟩, ⟨34, false, (203363/250000)⟩, ⟨123, true, (122433/500000)⟩, ⟨234, true, (36007/250000)⟩, ⟨29, true, (14853/125000)⟩, ⟨569, true, (298533/1000000)⟩, ⟨278, true, (47327/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨358, true, (29253/200000)⟩, ⟨36, true, (140467/1000000)⟩, ⟨34, false, (203363/250000)⟩, ⟨123, true, (122433/500000)⟩, ⟨234, true, (36007/250000)⟩, ⟨29, true, (14853/125000)⟩, ⟨569, true, (298533/1000000)⟩, ⟨278, true, (47327/125000)⟩, ⟨237, true, (340991/1000000)⟩, ⟨15, true, (3141/8000)⟩, ⟨48, true, (176153/500000)⟩, ⟨34, true, (394923/1000000)⟩, ⟨135, true, (714357/1000000)⟩, ⟨249, true, (721541/1000000)⟩, ⟨137, true, (73117/200000)⟩, ⟨367, true, (105101/1000000)⟩, ⟨378, true, (153497/1000000)⟩, ⟨78, true, (199889/500000)⟩, ⟨37, true, (417183/1000000)⟩, ⟨347, false, (230623/500000)⟩, ⟨469, true, (350807/1000000)⟩, ⟨279, false, (205279/500000)⟩, ⟨236, true, (62163/500000)⟩, ⟨467, true, (17939/125000)⟩, ⟨247, true, (372937/1000000)⟩, ⟨345, false, (285679/1000000)⟩, ⟨135, false, (108799/125000)⟩, ⟨13, true, (392393/1000000)⟩, ⟨589, true, (329439/1000000)⟩, ⟨489, true, (1112/3125)⟩, ⟨149, true, (143093/500000)⟩, ⟨139, true, (42971/125000)⟩, ⟨134, true, (1488/3125)⟩, ⟨259, true, (197611/500000)⟩, ⟨245, true, (10473/31250)⟩, ⟨89, true, (589277/1000000)⟩, ⟨59, true, (88339/250000)⟩, ⟨49, true, (59417/125000)⟩, ⟨24, true, (61539/200000)⟩, ⟨379, true, (131841/1000000)⟩, ⟨56, true, (12639/62500)⟩, ⟨26, true, (24339/200000)⟩, ⟨14, true, (339439/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 29, 30, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 58, 59, 64, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 104, [42, 29, 10, 30, 55], ⟨148, true, (264079/1000000)⟩⟩, ⟨.polynomial 69, [5, 66, 35, 71, 26], ⟨248, true, (155987/1000000)⟩⟩, ⟨.polynomial 12, [80, 64, 78, 14, 56], ⟨357, true, (175297/1000000)⟩⟩, ⟨.polynomial 71, [15, 68, 3, 70, 51], ⟨345, true, (25923/200000)⟩⟩, ⟨.polynomial 100, [31, 71, 13, 36, 30], ⟨14, true, (34057/100000)⟩⟩, ⟨.polynomial 72, [32, 67, 14, 19, 31], ⟨17, true, (103419/500000)⟩⟩, ⟨.polynomial 86, [14, 69, 30, 45, 25], ⟨279, true, (21919/125000)⟩⟩, ⟨.polynomial 95, [31, 65, 14, 70, 28], ⟨478, true, (85121/500000)⟩⟩]
def state89 : List Endpoint := [⟨478, true, (85121/500000)⟩, ⟨279, true, (21919/125000)⟩, ⟨17, true, (103419/500000)⟩, ⟨14, true, (34057/100000)⟩, ⟨345, true, (25923/200000)⟩, ⟨357, true, (175297/1000000)⟩, ⟨248, true, (155987/1000000)⟩, ⟨148, true, (264079/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 87, [22, 71, 47, 72, 27], ⟨179, true, (50147/500000)⟩⟩, ⟨.polynomial 101, [78, 45, 77, 18, 40, 49, 66], ⟨169, true, (31693/200000)⟩⟩, ⟨.polynomial 18, [6, 4, 77, 28, 42, 86, 36], ⟨47, true, (53851/250000)⟩⟩, ⟨.polynomial 20, [23, 52, 20, 33, 38, 82, 68], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 74, [77, 34, 12, 84, 82, 83, 37], ⟨268, true, (118363/1000000)⟩⟩, ⟨.polynomial 105, [51, 82, 85, 40, 90, 16, 59], ⟨26, true, (121887/1000000)⟩⟩, ⟨.polynomial 76, [91, 28, 37, 41, 3, 83, 60], ⟨67, true, (38261/250000)⟩⟩, ⟨.polynomial 77, [92, 46, 35, 42, 52, 84, 61], ⟨69, true, (11863/40000)⟩⟩]
def state90 : List Endpoint := [⟨69, true, (11863/40000)⟩, ⟨67, true, (38261/250000)⟩, ⟨26, true, (121887/1000000)⟩, ⟨268, true, (118363/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨47, true, (53851/250000)⟩, ⟨169, true, (31693/200000)⟩, ⟨179, true, (50147/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 96, [87, 47, 22, 19, 49, 85, 42], ⟨269, true, (32589/200000)⟩⟩, ⟨.polynomial 22, [15, 85, 46, 39, 30, 61, 67], ⟨346, true, (161757/1000000)⟩⟩, ⟨.polynomial 97, [45, 38, 49, 95, 93, 0, 74], ⟨146, true, (44439/200000)⟩⟩, ⟨.polynomial 29, [57, 79, 32, 95, 24, 85, 74], ⟨257, true, (12723/100000)⟩⟩, ⟨.polynomial 88, [30, 80, 49, 96, 55, 86, 75], ⟨578, true, (143783/1000000)⟩⟩, ⟨.polynomial 79, [20, 89, 64, 41, 91, 11, 67], ⟨689, true, (200993/1000000)⟩⟩, ⟨.polynomial 102, [33, 13, 17, 61, 49, 85, 68], ⟨79, true, (6713/40000)⟩⟩, ⟨.polynomial 33, [35, 81, 66, 83, 23, 14, 71], ⟨379, true, (26373/200000)⟩⟩]
def state91 : List Endpoint := [⟨379, true, (26373/200000)⟩, ⟨79, true, (6713/40000)⟩, ⟨689, true, (200993/1000000)⟩, ⟨578, true, (143783/1000000)⟩, ⟨257, true, (12723/100000)⟩, ⟨146, true, (44439/200000)⟩, ⟨346, true, (161757/1000000)⟩, ⟨269, true, (32589/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨379, true, (26373/200000)⟩, ⟨79, true, (6713/40000)⟩, ⟨689, true, (200993/1000000)⟩, ⟨578, true, (143783/1000000)⟩, ⟨257, true, (12723/100000)⟩, ⟨146, true, (44439/200000)⟩, ⟨346, true, (161757/1000000)⟩, ⟨269, true, (32589/200000)⟩, ⟨69, true, (11863/40000)⟩, ⟨67, true, (38261/250000)⟩, ⟨26, true, (121887/1000000)⟩, ⟨268, true, (118363/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨47, true, (53851/250000)⟩, ⟨169, true, (31693/200000)⟩, ⟨179, true, (50147/500000)⟩, ⟨478, true, (85121/500000)⟩, ⟨279, true, (21919/125000)⟩, ⟨17, true, (103419/500000)⟩, ⟨345, true, (25923/200000)⟩, ⟨357, true, (175297/1000000)⟩, ⟨248, true, (155987/1000000)⟩, ⟨36, true, (140467/1000000)⟩, ⟨34, false, (203363/250000)⟩, ⟨237, true, (340991/1000000)⟩, ⟨48, true, (176153/500000)⟩, ⟨135, true, (714357/1000000)⟩, ⟨249, true, (721541/1000000)⟩, ⟨137, true, (73117/200000)⟩, ⟨367, true, (105101/1000000)⟩, ⟨378, true, (153497/1000000)⟩, ⟨78, true, (199889/500000)⟩, ⟨37, true, (417183/1000000)⟩, ⟨589, true, (329439/1000000)⟩, ⟨489, true, (1112/3125)⟩, ⟨245, true, (10473/31250)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 32, 34, 36, 37, 38, 39, 40, 41, 42, 52, 53, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 103, [35, 2, 63, 34, 64, 33, 43], ⟨456, true, (74781/500000)⟩⟩, ⟨.polynomial 106, [11, 70, 65], ⟨24, true, (307887/1000000)⟩⟩, ⟨.polynomial 34, [24, 71, 8], ⟨34, true, (49403/125000)⟩⟩, ⟨.polynomial 35, [16, 4, 58], ⟨49, true, (476229/1000000)⟩⟩, ⟨.polynomial 36, [72, 22, 58], ⟨15, true, (196419/500000)⟩⟩, ⟨.polynomial 40, [69, 68, 4], ⟨245, true, (167781/500000)⟩⟩, ⟨.polynomial 42, [10, 23, 58], ⟨259, true, (197791/500000)⟩⟩, ⟨.polynomial 89, [13, 68, 12], ⟨134, true, (59619/125000)⟩⟩]
def state92 : List Endpoint := [⟨134, true, (59619/125000)⟩, ⟨259, true, (197791/500000)⟩, ⟨245, true, (167781/500000)⟩, ⟨15, true, (196419/500000)⟩, ⟨49, true, (476229/1000000)⟩, ⟨34, true, (49403/125000)⟩, ⟨24, true, (307887/1000000)⟩, ⟨456, true, (74781/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 45, [69, 68, 22], ⟨139, true, (68893/200000)⟩⟩, ⟨.polynomial 90, [65, 64, 24], ⟨149, true, (143147/500000)⟩⟩, ⟨.polynomial 46, [26, 65, 60], ⟨489, true, (178121/500000)⟩⟩, ⟨.polynomial 53, [6], ⟨13, true, (196419/500000)⟩⟩, ⟨.polynomial 54, [4], ⟨145, false, (65381/125000)⟩⟩, ⟨.polynomial 55, [32], ⟨135, false, (174077/200000)⟩⟩, ⟨.polynomial 55, [40], ⟨345, false, (285643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [38, 21, 84, 37, 83, 35, 73], ⟨567, true, (12801/125000)⟩⟩]
def state93 : List Endpoint := [⟨567, true, (12801/125000)⟩, ⟨345, false, (285643/1000000)⟩, ⟨135, false, (174077/200000)⟩, ⟨145, false, (65381/125000)⟩, ⟨13, true, (196419/500000)⟩, ⟨489, true, (178121/500000)⟩, ⟨149, true, (143147/500000)⟩, ⟨139, true, (68893/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [39, 22, 85, 38, 34, 44, 72], ⟨167, true, (367/2500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [65, 77, 25, 39, 42, 79, 6], ⟨468, true, (166507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [66, 78, 26, 40, 49, 48, 68], ⟨678, true, (37229/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 73, 37, 87, 29, 82, 31], ⟨267, true, (13957/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [67, 74, 38, 88, 8, 6], ⟨137, false, (71217/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 73, 22, 89, 19, 15, 48], ⟨247, true, (93303/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [60, 3, 88, 31, 94, 46, 87], ⟨236, true, (124353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [68, 78, 40, 1, 68], ⟨279, false, (410283/1000000)⟩⟩]
def state94 : List Endpoint := [⟨279, false, (410283/1000000)⟩, ⟨236, true, (124353/1000000)⟩, ⟨247, true, (93303/250000)⟩, ⟨137, false, (71217/125000)⟩, ⟨267, true, (13957/125000)⟩, ⟨678, true, (37229/250000)⟩, ⟨468, true, (166507/1000000)⟩, ⟨167, true, (367/2500)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [68, 75, 35, 36, 51, 14, 13], ⟨469, true, (70207/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [69, 76, 36, 37, 42, 40, 75], ⟨679, true, (4127/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 80, 54, 46, 14, 21], ⟨17, true, (3234/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 81, 55, 47, 12, 66], ⟨347, false, (461101/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [7, 11, 57, 89, 16, 60], ⟨36, true, (70283/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 12, 58, 90, 55, 49], ⟨356, true, (80197/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 84, 86, 88, 27, 100, 18], ⟨37, true, (417591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 81, 86, 47, 37, 68, 91], ⟨367, true, (105123/1000000)⟩⟩]
def state95 : List Endpoint := [⟨367, true, (105123/1000000)⟩, ⟨37, true, (417591/1000000)⟩, ⟨356, true, (80197/500000)⟩, ⟨36, true, (70283/500000)⟩, ⟨347, false, (461101/1000000)⟩, ⟨17, true, (3234/15625)⟩, ⟨679, true, (4127/40000)⟩, ⟨469, true, (70207/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨367, true, (105123/1000000)⟩, ⟨37, true, (417591/1000000)⟩, ⟨356, true, (80197/500000)⟩, ⟨36, true, (70283/500000)⟩, ⟨347, false, (461101/1000000)⟩, ⟨17, true, (3234/15625)⟩, ⟨679, true, (4127/40000)⟩, ⟨469, true, (70207/200000)⟩, ⟨279, false, (410283/1000000)⟩, ⟨236, true, (124353/1000000)⟩, ⟨247, true, (93303/250000)⟩, ⟨137, false, (71217/125000)⟩, ⟨267, true, (13957/125000)⟩, ⟨678, true, (37229/250000)⟩, ⟨468, true, (166507/1000000)⟩, ⟨567, true, (12801/125000)⟩, ⟨345, false, (285643/1000000)⟩, ⟨135, false, (174077/200000)⟩, ⟨13, true, (196419/500000)⟩, ⟨489, true, (178121/500000)⟩, ⟨139, true, (68893/200000)⟩, ⟨134, true, (59619/125000)⟩, ⟨259, true, (197791/500000)⟩, ⟨245, true, (167781/500000)⟩, ⟨49, true, (476229/1000000)⟩, ⟨379, true, (26373/200000)⟩, ⟨578, true, (143783/1000000)⟩, ⟨346, true, (161757/1000000)⟩, ⟨269, true, (32589/200000)⟩, ⟨26, true, (121887/1000000)⟩, ⟨268, true, (118363/1000000)⟩, ⟨345, true, (25923/200000)⟩, ⟨357, true, (175297/1000000)⟩, ⟨248, true, (155987/1000000)⟩, ⟨135, true, (714357/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43513710777/63001000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 32, 35, 38, 39, 42, 43, 51, 52, 53, 58, 68, 69, 71, 72, 73, 74, 75, 76, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [38, 45, 47, 26, 34, 35, 20], ⟨137, true, (365757/1000000)⟩⟩, ⟨.polynomial 56, [13, 7], ⟨249, true, (721681/1000000)⟩⟩, ⟨.polynomial 57, [2, 17], ⟨135, true, (714381/1000000)⟩⟩, ⟨.polynomial 99, [6, 66, 30], ⟨34, true, (395323/1000000)⟩⟩, ⟨.polynomial 59, [67, 64, 18], ⟨48, true, (352507/1000000)⟩⟩, ⟨.polynomial 60, [67, 10, 54], ⟨15, true, (24561/62500)⟩⟩, ⟨.polynomial 91, [15, 63, 8], ⟨235, true, (377747/1000000)⟩⟩, ⟨.polynomial 83, [16, 19, 7], ⟨237, true, (85283/250000)⟩⟩]
def state96 : List Endpoint := [⟨237, true, (85283/250000)⟩, ⟨235, true, (377747/1000000)⟩, ⟨15, true, (24561/62500)⟩, ⟨48, true, (352507/1000000)⟩, ⟨34, true, (395323/1000000)⟩, ⟨135, true, (714381/1000000)⟩, ⟨249, true, (721681/1000000)⟩, ⟨137, true, (365757/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 62, [17, 36, 62], ⟨239, true, (190149/500000)⟩⟩, ⟨.polynomial 92, [21, 39, 22], ⟨278, true, (75787/200000)⟩⟩, ⟨.polynomial 93, [25, 57, 16], ⟨569, true, (298583/1000000)⟩⟩, ⟨.polynomial 4, [70, 9, 2, 44, 52], ⟨234, true, (72127/500000)⟩⟩, ⟨.polynomial 6, [78, 9, 30, 5, 56], ⟨123, true, (122551/500000)⟩⟩, ⟨.polynomial 84, [57, 50, 31, 44, 10], ⟨34, false, (40667/50000)⟩⟩, ⟨.polynomial 85, [32, 14, 15, 69, 25], ⟨36, true, (17581/125000)⟩⟩, ⟨.polynomial 7, [46, 50, 71, 12, 52], ⟨358, true, (146271/1000000)⟩⟩]
def state97 : List Endpoint := [⟨358, true, (146271/1000000)⟩, ⟨36, true, (17581/125000)⟩, ⟨34, false, (40667/50000)⟩, ⟨123, true, (122551/500000)⟩, ⟨234, true, (72127/500000)⟩, ⟨569, true, (298583/1000000)⟩, ⟨278, true, (75787/200000)⟩, ⟨239, true, (190149/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 68, [13, 16, 48, 71, 27], ⟨356, true, (80213/500000)⟩⟩, ⟨.polynomial 69, [5, 69, 40, 73, 33], ⟨248, true, (156219/1000000)⟩⟩, ⟨.polynomial 12, [82, 67, 80, 15, 61], ⟨357, true, (175301/1000000)⟩⟩, ⟨.polynomial 71, [16, 71, 3, 72, 58], ⟨345, true, (6481/50000)⟩⟩, ⟨.polynomial 100, [38, 73, 14, 41, 37], ⟨14, true, (68253/200000)⟩⟩, ⟨.polynomial 72, [39, 70, 15, 20, 38], ⟨17, true, (25889/125000)⟩⟩, ⟨.polynomial 86, [14, 72, 32, 47, 26], ⟨279, true, (175533/1000000)⟩⟩, ⟨.polynomial 95, [33, 68, 13, 73, 31], ⟨478, true, (170491/1000000)⟩⟩]
def state98 : List Endpoint := [⟨478, true, (170491/1000000)⟩, ⟨279, true, (175533/1000000)⟩, ⟨17, true, (25889/125000)⟩, ⟨14, true, (68253/200000)⟩, ⟨345, true, (6481/50000)⟩, ⟨357, true, (175301/1000000)⟩, ⟨248, true, (156219/1000000)⟩, ⟨356, true, (80213/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨478, true, (170491/1000000)⟩, ⟨279, true, (175533/1000000)⟩, ⟨17, true, (25889/125000)⟩, ⟨14, true, (68253/200000)⟩, ⟨345, true, (6481/50000)⟩, ⟨357, true, (175301/1000000)⟩, ⟨248, true, (156219/1000000)⟩, ⟨356, true, (80213/500000)⟩, ⟨358, true, (146271/1000000)⟩, ⟨36, true, (17581/125000)⟩, ⟨34, false, (40667/50000)⟩, ⟨123, true, (122551/500000)⟩, ⟨569, true, (298583/1000000)⟩, ⟨237, true, (85283/250000)⟩, ⟨15, true, (24561/62500)⟩, ⟨48, true, (352507/1000000)⟩, ⟨34, true, (395323/1000000)⟩, ⟨135, true, (714381/1000000)⟩, ⟨249, true, (721681/1000000)⟩, ⟨137, true, (365757/1000000)⟩, ⟨347, false, (461101/1000000)⟩, ⟨469, true, (70207/200000)⟩, ⟨236, true, (124353/1000000)⟩, ⟨345, false, (285643/1000000)⟩, ⟨135, false, (174077/200000)⟩, ⟨13, true, (196419/500000)⟩, ⟨489, true, (178121/500000)⟩, ⟨139, true, (68893/200000)⟩, ⟨259, true, (197791/500000)⟩, ⟨49, true, (476229/1000000)⟩, ⟨379, true, (26373/200000)⟩, ⟨26, true, (121887/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 28, 31, 33, 40, 41, 42, 43, 44, 46, 48, 49, 53, 60, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 87, [19, 43, 30, 44, 20], ⟨179, true, (20073/200000)⟩⟩, ⟨.polynomial 20, [18, 32, 15, 23, 26, 51, 38], ⟨126, true, (98389/500000)⟩⟩, ⟨.polynomial 74, [47, 24, 10, 53, 51, 52, 25], ⟨268, true, (118389/1000000)⟩⟩, ⟨.polynomial 77, [59, 30, 24, 28, 32, 51, 36], ⟨69, true, (297121/1000000)⟩⟩, ⟨.polynomial 96, [54, 31, 16, 15, 32, 52, 28], ⟨269, true, (81577/500000)⟩⟩, ⟨.polynomial 22, [11, 52, 31, 27, 23, 37, 40], ⟨346, true, (40467/250000)⟩⟩, ⟨.polynomial 102, [22, 5, 9, 36, 31, 49, 39], ⟨79, true, (33623/200000)⟩⟩, ⟨.polynomial 107, [16, 3, 54], ⟨39, true, (530769/1000000)⟩⟩]
def state99 : List Endpoint := [⟨39, true, (530769/1000000)⟩, ⟨79, true, (33623/200000)⟩, ⟨346, true, (40467/250000)⟩, ⟨269, true, (81577/500000)⟩, ⟨69, true, (297121/1000000)⟩, ⟨268, true, (118389/1000000)⟩, ⟨126, true, (98389/500000)⟩, ⟨179, true, (20073/200000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 36, [63, 10, 50], ⟨15, true, (49139/125000)⟩⟩, ⟨.polynomial 38, [64, 2, 49], ⟨59, true, (70823/200000)⟩⟩, ⟨.polynomial 39, [32, 60, 17], ⟨235, true, (377779/1000000)⟩⟩, ⟨.polynomial 108, [33, 6, 58], ⟨239, true, (380507/1000000)⟩⟩, ⟨.polynomial 90, [56, 55, 11], ⟨149, true, (57273/200000)⟩⟩, ⟨.polynomial 46, [13, 56, 51], ⟨489, true, (356491/1000000)⟩⟩, ⟨.polynomial 53, [5], ⟨13, true, (49139/125000)⟩⟩, ⟨.polynomial 55, [19], ⟨135, false, (43519/50000)⟩⟩]
def state100 : List Endpoint := [⟨135, false, (43519/50000)⟩, ⟨13, true, (49139/125000)⟩, ⟨489, true, (356491/1000000)⟩, ⟨149, true, (57273/200000)⟩, ⟨239, true, (380507/1000000)⟩, ⟨235, true, (377779/1000000)⟩, ⟨59, true, (70823/200000)⟩, ⟨15, true, (49139/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 55, [33], ⟨345, false, (285619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [27, 11, 73, 26, 8, 34, 63], ⟨156, true, (351493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 57, 15, 16, 36, 5, 4], ⟨469, true, (175589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [3, 61, 38, 24, 4, 10], ⟨17, true, (259/1250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 58, 63, 20, 14, 52, 67], ⟨367, true, (52569/500000)⟩⟩]
def state101 : List Endpoint := [⟨367, true, (52569/500000)⟩, ⟨17, true, (259/1250)⟩, ⟨469, true, (175589/500000)⟩, ⟨156, true, (351493/1000000)⟩, ⟨345, false, (285619/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-530769/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-49139/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-352507/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-70823/200000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-377779/1000000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-380507/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-721681/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((-714381/1000000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-714381/1000000),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-356491/1000000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-57273/200000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-351493/1000000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-85283/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-259/1250),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-52569/500000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-175533/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-297121/1000000),[])]
def factor23 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-175589/500000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (530769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((530769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (49139/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((49139/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (352507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((352507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (70823/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((70823/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (377779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((377779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (380507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((380507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (721681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((721681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (285619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((285619/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (714381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((714381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (356491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((356491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (57273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((57273/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (351493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((351493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (85283/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((85283/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (259/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((259/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (52569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((52569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (175533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((175533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (297121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((297121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (175589/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((175589/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125523/1000000),(420107/1000000)), ((62091/500000),(118781/250000)), ((605227/1000000),(86473/100000)), ((238859/500000),(101629/125000)), ((605227/1000000),(86473/100000)), ((579907/1000000),(874421/1000000)), ((352967/1000000),(680679/1000000)), ((218507/1000000),(275097/500000)), ((299697/1000000),(314201/500000)), ((303919/500000),(434109/500000)), ((778599/1000000),1), ((125523/1000000),(113453/250000)), ((62091/500000),(89371/200000)), ((823991/1000000),1)]

def box0 : Box := [((31/251),(427989/1000000)), ((31/251),(123997/250000)), ((266919/500000),(220/251)), ((119003/250000),(220/251)), ((529671/1000000),(220/251)), ((572011/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(295991/500000)), ((232417/1000000),(161721/250000)), ((69039/125000),(220/251)), ((702049/1000000),1), ((31/251),(130997/250000)), ((31/251),(236241/500000)), ((751483/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(266919/500000)⟩, ⟨1,0,false,(427989/1000000)⟩, ⟨1,5,true,(572011/1000000)⟩, ⟨2,3,true,(119003/250000)⟩, ⟨2,11,false,(130997/250000)⟩, ⟨3,12,false,(236241/500000)⟩, ⟨4,1,false,(124679/250000)⟩, ⟨5,1,false,(123997/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(427989/1000000)), ((31/251),(123997/250000)), ((266919/500000),(220/251)), ((119003/250000),(411611/500000)), ((118617/200000),(220/251)), ((572011/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(295991/500000)), ((232417/1000000),(161721/250000)), ((69039/125000),(220/251)), ((705629/1000000),1), ((31/251),(247193/500000)), ((31/251),(14023/31250)), ((784113/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(14023/31250)⟩, ⟨6,13,true,(784113/1000000)⟩, ⟨7,10,true,(705629/1000000)⟩, ⟨8,4,true,(535929/1000000)⟩, ⟨9,3,false,(425551/500000)⟩, ⟨10,4,true,(118617/200000)⟩, ⟨11,11,false,(247193/500000)⟩, ⟨12,3,false,(411611/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(427989/1000000)), ((31/251),(243647/500000)), ((266919/500000),(220/251)), ((119003/250000),(411611/500000)), ((118617/200000),(220/251)), ((572011/1000000),(220/251)), ((79543/250000),(27993/40000)), ((43301/200000),(574663/1000000)), ((149519/500000),(161721/250000)), ((60291/100000),(220/251)), ((705629/1000000),1), ((31/251),(247193/500000)), ((31/251),(14023/31250)), ((815297/1000000),1)]
def cutGroup2 : List Cut := [⟨13,13,true,(815297/1000000)⟩, ⟨14,7,false,(574663/1000000)⟩, ⟨15,1,false,(243647/500000)⟩, ⟨16,8,true,(27517/100000)⟩, ⟨17,6,false,(27993/40000)⟩, ⟨18,8,true,(149519/500000)⟩, ⟨19,9,true,(60291/100000)⟩, ⟨20,6,true,(79543/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(427989/1000000)), ((31/251),(243647/500000)), ((118617/200000),(867089/1000000)), ((119003/250000),(411611/500000)), ((118617/200000),(867089/1000000)), ((572011/1000000),(87493/100000)), ((88023/250000),(690883/1000000)), ((43301/200000),(110647/200000)), ((149519/500000),(161721/250000)), ((60291/100000),(220/251)), ((705629/1000000),1), ((31/251),(247193/500000)), ((24753/200000),(14023/31250)), ((815297/1000000),1)]
def cutGroup3 : List Cut := [⟨21,6,false,(690883/1000000)⟩, ⟨22,6,true,(88023/250000)⟩, ⟨23,7,false,(110647/200000)⟩, ⟨24,2,true,(118617/200000)⟩, ⟨25,2,false,(867089/1000000)⟩, ⟨26,4,false,(867089/1000000)⟩, ⟨27,5,false,(87493/100000)⟩, ⟨28,12,true,(24753/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125113/1000000),(421561/1000000)), ((12403/100000),(243647/500000)), ((118617/200000),(867089/1000000)), ((119003/250000),(411611/500000)), ((118617/200000),(867089/1000000)), ((289241/500000),(87493/100000)), ((88023/250000),(690883/1000000)), ((43301/200000),(110647/200000)), ((149519/500000),(161721/250000)), ((60291/100000),(220/251)), ((705629/1000000),1), ((62579/500000),(94143/200000)), ((12403/100000),(14023/31250)), ((815297/1000000),1)]
def cutGroup4 : List Cut := [⟨29,1,true,(24753/200000)⟩, ⟨30,0,true,(125113/1000000)⟩, ⟨31,1,true,(12403/100000)⟩, ⟨1,0,false,(421561/1000000)⟩, ⟨1,5,true,(289241/500000)⟩, ⟨2,11,false,(94143/200000)⟩, ⟨32,12,true,(12403/100000)⟩, ⟨33,11,true,(62579/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125113/1000000),(421561/1000000)), ((12403/100000),(243291/500000)), ((118617/200000),(34671/40000)), ((119003/250000),(409391/500000)), ((603337/1000000),(867089/1000000)), ((289241/500000),(87493/100000)), ((88023/250000),(690883/1000000)), ((43301/200000),(110647/200000)), ((149519/500000),(161721/250000)), ((60291/100000),(220/251)), ((9599/12500),1), ((62579/500000),(459827/1000000)), ((12403/100000),(448159/1000000)), ((102983/125000),1)]
def cutGroup5 : List Cut := [⟨5,1,false,(243291/500000)⟩, ⟨6,12,false,(448159/1000000)⟩, ⟨6,13,true,(102983/125000)⟩, ⟨7,2,false,(34671/40000)⟩, ⟨7,10,true,(9599/12500)⟩, ⟨9,3,false,(409391/500000)⟩, ⟨10,4,true,(603337/1000000)⟩, ⟨11,11,false,(459827/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125113/1000000),(421561/1000000)), ((12403/100000),(19103/40000)), ((118617/200000),(34671/40000)), ((119003/250000),(814699/1000000)), ((603337/1000000),(867089/1000000)), ((289241/500000),(437421/500000)), ((88023/250000),(690883/1000000)), ((13633/62500),(110647/200000)), ((299563/1000000),(159187/250000)), ((121039/200000),(437421/500000)), ((9599/12500),1), ((62579/500000),(459827/1000000)), ((12403/100000),(448159/1000000)), ((102983/125000),1)]
def cutGroup6 : List Cut := [⟨12,3,false,(814699/1000000)⟩, ⟨34,5,false,(437421/500000)⟩, ⟨15,1,false,(19103/40000)⟩, ⟨35,9,false,(437421/500000)⟩, ⟨18,8,true,(299563/1000000)⟩, ⟨19,9,true,(121039/200000)⟩, ⟨36,8,false,(159187/250000)⟩, ⟨37,7,true,(13633/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125211/1000000),(421561/1000000)), ((12403/100000),(19103/40000)), ((603337/1000000),(432559/500000)), ((119003/250000),(814699/1000000)), ((603337/1000000),(34671/40000)), ((289241/500000),(437421/500000)), ((352797/1000000),(21327/31250)), ((13633/62500),(275353/500000)), ((299563/1000000),(159187/250000)), ((121039/200000),(437421/500000)), ((9599/12500),1), ((125211/1000000),(459827/1000000)), ((12403/100000),(448159/1000000)), ((102983/125000),1)]
def cutGroup7 : List Cut := [⟨21,6,false,(21327/31250)⟩, ⟨22,6,true,(352797/1000000)⟩, ⟨23,7,false,(275353/500000)⟩, ⟨24,2,true,(603337/1000000)⟩, ⟨24,4,false,(34671/40000)⟩, ⟨38,0,true,(125211/1000000)⟩, ⟨39,11,true,(125211/1000000)⟩, ⟨25,2,false,(432559/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25101/200000),(420107/1000000)), ((31041/250000),(19103/40000)), ((603337/1000000),(432559/500000)), ((119003/250000),(814699/1000000)), ((603337/1000000),(432559/500000)), ((579907/1000000),(874509/1000000)), ((352797/1000000),(21327/31250)), ((13633/62500),(275353/500000)), ((299563/1000000),(159187/250000)), ((121039/200000),(437421/500000)), ((9599/12500),1), ((125211/1000000),(459827/1000000)), ((31029/250000),(448159/1000000)), ((102983/125000),1)]
def cutGroup8 : List Cut := [⟨26,4,false,(432559/500000)⟩, ⟨27,5,false,(874509/1000000)⟩, ⟨28,12,true,(31029/250000)⟩, ⟨29,1,true,(31029/250000)⟩, ⟨30,0,true,(25101/200000)⟩, ⟨31,1,true,(31041/250000)⟩, ⟨1,0,false,(420107/1000000)⟩, ⟨1,5,true,(579907/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25101/200000),(420107/1000000)), ((31041/250000),(19103/40000)), ((603337/1000000),(865059/1000000)), ((238859/500000),(406881/500000)), ((603337/1000000),(432559/500000)), ((579907/1000000),(874509/1000000)), ((352797/1000000),(21327/31250)), ((13633/62500),(275353/500000)), ((299563/1000000),(159187/250000)), ((121039/200000),(437421/500000)), ((778599/1000000),1), ((125513/1000000),(459827/1000000)), ((31041/250000),(89371/200000)), ((823991/1000000),1)]
def cutGroup9 : List Cut := [⟨2,3,true,(238859/500000)⟩, ⟨32,12,true,(31041/250000)⟩, ⟨33,11,true,(125513/1000000)⟩, ⟨6,12,false,(89371/200000)⟩, ⟨6,13,true,(823991/1000000)⟩, ⟨7,2,false,(865059/1000000)⟩, ⟨7,10,true,(778599/1000000)⟩, ⟨9,3,false,(406881/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((25101/200000),(420107/1000000)), ((31041/250000),(118781/250000)), ((603337/1000000),(865059/1000000)), ((238859/500000),(101629/125000)), ((605227/1000000),(432559/500000)), ((579907/1000000),(874487/1000000)), ((352797/1000000),(21327/31250)), ((13633/62500),(275353/500000)), ((299697/1000000),(159187/250000)), ((121039/200000),(434109/500000)), ((778599/1000000),1), ((125513/1000000),(113453/250000)), ((31041/250000),(89371/200000)), ((823991/1000000),1)]
def cutGroup10 : List Cut := [⟨10,4,true,(605227/1000000)⟩, ⟨11,11,false,(113453/250000)⟩, ⟨12,3,false,(101629/125000)⟩, ⟨34,5,false,(874487/1000000)⟩, ⟨15,1,false,(118781/250000)⟩, ⟨35,9,false,(874487/1000000)⟩, ⟨40,9,false,(434109/500000)⟩, ⟨18,8,true,(299697/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((25101/200000),(420107/1000000)), ((31041/250000),(118781/250000)), ((605227/1000000),(865059/1000000)), ((238859/500000),(101629/125000)), ((605227/1000000),(865059/1000000)), ((579907/1000000),(874487/1000000)), ((352967/1000000),(680679/1000000)), ((218507/1000000),(275097/500000)), ((299697/1000000),(314201/500000)), ((303919/500000),(434109/500000)), ((778599/1000000),1), ((125513/1000000),(113453/250000)), ((31041/250000),(89371/200000)), ((823991/1000000),1)]
def cutGroup11 : List Cut := [⟨19,9,true,(303919/500000)⟩, ⟨36,8,false,(314201/500000)⟩, ⟨37,7,true,(218507/1000000)⟩, ⟨21,6,false,(680679/1000000)⟩, ⟨22,6,true,(352967/1000000)⟩, ⟨23,7,false,(275097/500000)⟩, ⟨24,2,true,(605227/1000000)⟩, ⟨24,4,false,(865059/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨38,0,true,(125523/1000000)⟩, ⟨39,11,true,(125523/1000000)⟩, ⟨25,2,false,(86473/100000)⟩, ⟨26,4,false,(86473/100000)⟩, ⟨27,5,false,(874421/1000000)⟩, ⟨28,12,true,(62091/500000)⟩, ⟨29,1,true,(62091/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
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
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  exact coordinate_bounds p hbox hs hstate101


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((26045660531/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-59881169379/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1183677117/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-56769794851/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-124986879459/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-30602116611/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2998726229/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-27080273829/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-57452120657/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9419291053/200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3000681807/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2581304429/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (335700465413/500000000000)⟩, ⟨569, false, (144683269541/250000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨359, false, (185137/250000)⟩, ⟨135, false, (86473/100000)⟩, ⟨349, false, (19646949461/25000000000)⟩, ⟨134, false, (837266719697/1000000000000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨245, false, (64601414469/100000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨235, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨58, false, (874477/1000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨48, false, (687509/1000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨25, false, (319400103921/500000000000)⟩, ⟨24, false, (6067950977/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (44042450883/125000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (23814226247/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (48780096441/250000000000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (80628672563/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (396985570753/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (960475859/4000000000)⟩, ⟨39, true, (148305614571/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨34, true, (67736184653/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (335700465413/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((335700465413/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (144683269541/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((144683269541/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (5081327977/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((5081327977/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (64352765953/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((64352765953/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (93151333119/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((93151333119/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (50845889397/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((50845889397/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4979210899/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4979210899/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (185137/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((185137/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (86473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((86473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (19646949461/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((19646949461/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (837266719697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((837266719697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (411094466581/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((411094466581/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (433398795601/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((433398795601/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (64601414469/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((64601414469/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (185137/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((185137/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (185137/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((185137/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (874477/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((874477/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (374449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((374449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (161898048349/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((161898048349/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (874477/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874477/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32379728377/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32379728377/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (83074072051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83074072051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (687509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((687509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6498216611/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6498216611/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3039524141/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3039524141/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (319400103921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((319400103921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6067950977/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6067950977/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (44042450883/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-44042450883/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (23814226247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-23814226247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (48780096441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-48780096441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (49154110603/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-49154110603/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (13527/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13527/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (80628672563/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-80628672563/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (132838638391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-132838638391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (396985570753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-396985570753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (960475859/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-960475859/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (148305614571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-148305614571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (605227/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-605227/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (67736184653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-67736184653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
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
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [[(-1,[14, 489]), (-1,[48, 149]), (1,[49, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 68, 47], ⟨245, true, (35157/125000)⟩⟩, ⟨.polynomial 1, [60, 50, 42], ⟨349, true, (1191/3125)⟩⟩, ⟨.polynomial 2, [10, 56, 41], ⟨357, false, (49273/100000)⟩⟩, ⟨.polynomial 3, [98, 85, 96, 93, 31], ⟨13, true, (12873/100000)⟩⟩, ⟨.polynomial 4, [98, 70, 97, 74, 18], ⟨29, true, (52197/500000)⟩⟩, ⟨.polynomial 5, [81, 75, 80, 76, 16], ⟨234, true, (103319/1000000)⟩⟩, ⟨.polynomial 6, [80, 74, 79, 75, 21], ⟨126, true, (13453/100000)⟩⟩, ⟨.polynomial 7, [80, 74, 77, 75, 22], ⟨269, true, (17509/125000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (17509/125000)⟩, ⟨126, true, (13453/100000)⟩, ⟨234, true, (103319/1000000)⟩, ⟨29, true, (52197/500000)⟩, ⟨13, true, (12873/100000)⟩, ⟨357, false, (49273/100000)⟩, ⟨349, true, (1191/3125)⟩, ⟨245, true, (35157/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 61, 66, 65, 18], ⟨358, true, (61081/500000)⟩⟩, ⟨.polynomial 9, [69, 59, 7, 64, 15], ⟨346, true, (65197/500000)⟩⟩, ⟨.polynomial 10, [68, 62, 8, 63, 20], ⟨389, true, (157989/1000000)⟩⟩, ⟨.polynomial 11, [68, 61, 67, 66, 17], ⟨356, true, (72693/500000)⟩⟩, ⟨.polynomial 12, [6, 52, 82, 70, 21], ⟨248, true, (118807/1000000)⟩⟩, ⟨.polynomial 13, [73, 53, 71, 55, 22], ⟨148, true, (207521/1000000)⟩⟩, ⟨.polynomial 14, [104, 53, 95, 71, 36], ⟨357, true, (186579/1000000)⟩⟩, ⟨.polynomial 15, [96, 53, 95, 54, 37], ⟨578, true, (107609/1000000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (107609/1000000)⟩, ⟨357, true, (186579/1000000)⟩, ⟨148, true, (207521/1000000)⟩, ⟨248, true, (118807/1000000)⟩, ⟨356, true, (72693/500000)⟩, ⟨389, true, (157989/1000000)⟩, ⟨346, true, (65197/500000)⟩, ⟨358, true, (61081/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [104, 55, 97, 70, 13], ⟨17, true, (105319/1000000)⟩⟩, ⟨.polynomial 17, [12, 59, 96, 87, 40], ⟨129, true, (7047/62500)⟩⟩, ⟨.polynomial 18, [88, 48, 80, 59, 21], ⟨279, true, (70307/500000)⟩⟩, ⟨.polynomial 19, [49, 104, 59, 100, 60, 99, 39], ⟨478, true, (3289/25000)⟩⟩, ⟨.polynomial 20, [81, 3, 68, 108, 80, 101, 28], ⟨47, true, (159357/1000000)⟩⟩, ⟨.polynomial 21, [76, 88, 71, 90, 73, 89, 38], ⟨169, true, (60351/500000)⟩⟩, ⟨.polynomial 22, [65, 11, 54, 80, 63, 75, 26], ⟨378, true, (4233/40000)⟩⟩, ⟨.polynomial 23, [107, 12, 101, 21, 106, 73, 48], ⟨468, true, (93667/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (93667/1000000)⟩, ⟨378, true, (4233/40000)⟩, ⟨169, true, (60351/500000)⟩, ⟨47, true, (159357/1000000)⟩, ⟨478, true, (3289/25000)⟩, ⟨279, true, (70307/500000)⟩, ⟨129, true, (7047/62500)⟩, ⟨17, true, (105319/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [106, 73, 63, 110, 105, 76, 31], ⟨17, true, (26831/250000)⟩⟩, ⟨.polynomial 25, [24, 75, 93, 23, 98, 81, 41], ⟨456, true, (5911/50000)⟩⟩, ⟨.polynomial 26, [99, 75, 91, 24, 98, 76, 42], ⟨467, true, (47289/500000)⟩⟩, ⟨.polynomial 27, [117, 69, 109, 25, 23, 71, 35], ⟨49, true, (332083/1000000)⟩⟩, ⟨.polynomial 28, [5, 65, 58, 85, 17, 67, 30], ⟨379, true, (109563/1000000)⟩⟩, ⟨.polynomial 29, [123, 64, 1, 97, 24, 3, 42], ⟨56, true, (17279/125000)⟩⟩, ⟨.polynomial 30, [124, 64, 100, 111, 25, 76, 53], ⟨257, true, (30153/250000)⟩⟩, ⟨.polynomial 31, [105, 62, 73, 96, 13, 4, 44], ⟨167, true, (6139/62500)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (6139/62500)⟩, ⟨257, true, (30153/250000)⟩, ⟨56, true, (17279/125000)⟩, ⟨379, true, (109563/1000000)⟩, ⟨49, true, (332083/1000000)⟩, ⟨467, true, (47289/500000)⟩, ⟨456, true, (5911/50000)⟩, ⟨17, true, (26831/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [93, 0, 80, 83, 92, 68, 40], ⟨467, true, (19647/200000)⟩⟩, ⟨.polynomial 33, [71, 83, 86, 68, 24, 11, 41], ⟨689, true, (72481/500000)⟩⟩, ⟨.polynomial 34, [108, 64, 76, 97, 16, 14, 47], ⟨178, true, (162237/1000000)⟩⟩, ⟨.polynomial 35, [125, 67, 117, 6, 31, 69, 43], ⟨79, true, (22857/200000)⟩⟩, ⟨.polynomial 36, [93, 66, 89, 70, 27, 68, 38], ⟨379, true, (62637/500000)⟩⟩, ⟨.polynomial 37, [121, 115, 13], ⟨48, true, (279667/1000000)⟩⟩, ⟨.polynomial 38, [17, 2, 79], ⟨49, true, (183321/500000)⟩⟩, ⟨.polynomial 39, [120, 14, 78], ⟨15, true, (73331/250000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (73331/250000)⟩, ⟨49, true, (183321/500000)⟩, ⟨48, true, (279667/1000000)⟩, ⟨379, true, (62637/500000)⟩, ⟨79, true, (22857/200000)⟩, ⟨178, true, (162237/1000000)⟩, ⟨689, true, (72481/500000)⟩, ⟨467, true, (19647/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (73331/250000)⟩, ⟨49, true, (183321/500000)⟩, ⟨48, true, (279667/1000000)⟩, ⟨379, true, (62637/500000)⟩, ⟨79, true, (22857/200000)⟩, ⟨178, true, (162237/1000000)⟩, ⟨689, true, (72481/500000)⟩, ⟨467, true, (19647/200000)⟩, ⟨167, true, (6139/62500)⟩, ⟨257, true, (30153/250000)⟩, ⟨56, true, (17279/125000)⟩, ⟨456, true, (5911/50000)⟩, ⟨17, true, (26831/250000)⟩, ⟨169, true, (60351/500000)⟩, ⟨478, true, (3289/25000)⟩, ⟨279, true, (70307/500000)⟩, ⟨578, true, (107609/1000000)⟩, ⟨357, true, (186579/1000000)⟩, ⟨148, true, (207521/1000000)⟩, ⟨248, true, (118807/1000000)⟩, ⟨356, true, (72693/500000)⟩, ⟨346, true, (65197/500000)⟩, ⟨358, true, (61081/500000)⟩, ⟨269, true, (17509/125000)⟩, ⟨126, true, (13453/100000)⟩, ⟨29, true, (52197/500000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨569, false, (144683269541/250000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨359, false, (185137/250000)⟩, ⟨135, false, (86473/100000)⟩, ⟨349, false, (19646949461/25000000000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨245, false, (64601414469/100000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨235, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨58, false, (874477/1000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨48, false, (687509/1000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨24, false, (6067950977/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (396985570753/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (960475859/4000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨34, true, (67736184653/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 77, 79, 81, 82, 83, 84, 85, 86, 88, 90, 91, 93, 95, 97, 98, 100, 101, 103, 104, 108, 110, 113, 114, 116, 117, 118, 119, 120, 121, 124, 125, 127, 129, 130, 131, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 4, 58], ⟨59, true, (60057/200000)⟩⟩, ⟨.polynomial 41, [84, 79, 21], ⟨235, true, (165693/500000)⟩⟩, ⟨.polynomial 42, [82, 80, 13], ⟨245, true, (15211/50000)⟩⟩, ⟨.polynomial 43, [12, 18, 61], ⟨259, true, (177113/500000)⟩⟩, ⟨.polynomial 44, [38, 24, 75], ⟨156, false, (78293/125000)⟩⟩, ⟨.polynomial 45, [22, 8, 63], ⟨359, true, (404853/1000000)⟩⟩, ⟨.polynomial 46, [77, 75, 14], ⟨137, true, (4441/15625)⟩⟩, ⟨.polynomial 47, [78, 75, 20], ⟨139, true, (153351/500000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (153351/500000)⟩, ⟨137, true, (4441/15625)⟩, ⟨359, true, (404853/1000000)⟩, ⟨156, false, (78293/125000)⟩, ⟨259, true, (177113/500000)⟩, ⟨245, true, (15211/50000)⟩, ⟨235, true, (165693/500000)⟩, ⟨59, true, (60057/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 69, 63], ⟨469, true, (56847/200000)⟩⟩, ⟨.polynomial 49, [23, 70, 63], ⟨489, true, (7939/25000)⟩⟩, ⟨.polynomial 50, [70, 26, 15], ⟨158, true, (181423/500000)⟩⟩, ⟨.polynomial 51, [27, 69, 65], ⟨589, true, (293609/1000000)⟩⟩, ⟨.polynomial 52, [12, 7], ⟨16, true, (28433/250000)⟩⟩, ⟨.polynomial 53, [12, 40], ⟨69, true, (130407/1000000)⟩⟩, ⟨.polynomial 54, [5, 44], ⟨146, true, (154827/1000000)⟩⟩, ⟨.polynomial 55, [15], ⟨13, true, (73331/250000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (73331/250000)⟩, ⟨146, true, (154827/1000000)⟩, ⟨69, true, (130407/1000000)⟩, ⟨16, true, (28433/250000)⟩, ⟨589, true, (293609/1000000)⟩, ⟨158, true, (181423/500000)⟩, ⟨489, true, (7939/25000)⟩, ⟨469, true, (56847/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [83], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 57, [89], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 39, 106, 109, 105, 35, 84], ⟨567, true, (26113/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [71, 40, 107, 110, 31, 12, 82], ⟨167, true, (118861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [72, 41, 108, 111, 105, 12, 82], ⟨169, true, (70959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [71, 89, 7, 112, 107, 43, 9], ⟨568, true, (21657/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 82, 34, 109, 115, 97, 96], ⟨347, true, (43129/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [70, 83, 35, 110, 113, 45, 93], ⟨378, true, (1946/15625)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (1946/15625)⟩, ⟨347, true, (43129/200000)⟩, ⟨568, true, (21657/125000)⟩, ⟨169, true, (70959/500000)⟩, ⟨167, true, (118861/1000000)⟩, ⟨567, true, (26113/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [71, 84, 36, 111, 110, 13], ⟨578, true, (54559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 3, 109, 35, 122, 23, 107], ⟨236, true, (7397/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 84, 30, 113, 122, 23, 105], ⟨247, true, (42881/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 85, 31, 114, 121, 105, 50], ⟨267, true, (99759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [73, 86, 32, 115, 30, 93, 18], ⟨478, true, (30411/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 86, 113, 16, 118, 96, 94], ⟨456, true, (134367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 50, 108, 4, 125, 14, 30], ⟨16, true, (37543/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [72, 99, 54, 5, 107, 7, 85], ⟨678, true, (30581/250000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (30581/250000)⟩, ⟨16, true, (37543/250000)⟩, ⟨456, true, (134367/1000000)⟩, ⟨478, true, (30411/200000)⟩, ⟨267, true, (99759/1000000)⟩, ⟨247, true, (42881/125000)⟩, ⟨236, true, (7397/62500)⟩, ⟨578, true, (54559/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (30581/250000)⟩, ⟨16, true, (37543/250000)⟩, ⟨456, true, (134367/1000000)⟩, ⟨478, true, (30411/200000)⟩, ⟨267, true, (99759/1000000)⟩, ⟨247, true, (42881/125000)⟩, ⟨236, true, (7397/62500)⟩, ⟨578, true, (54559/500000)⟩, ⟨347, true, (43129/200000)⟩, ⟨169, true, (70959/500000)⟩, ⟨167, true, (118861/1000000)⟩, ⟨567, true, (26113/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (73331/250000)⟩, ⟨146, true, (154827/1000000)⟩, ⟨489, true, (7939/25000)⟩, ⟨139, true, (153351/500000)⟩, ⟨359, true, (404853/1000000)⟩, ⟨259, true, (177113/500000)⟩, ⟨245, true, (15211/50000)⟩, ⟨59, true, (60057/200000)⟩, ⟨15, true, (73331/250000)⟩, ⟨49, true, (183321/500000)⟩, ⟨379, true, (62637/500000)⟩, ⟨689, true, (72481/500000)⟩, ⟨279, true, (70307/500000)⟩, ⟨357, true, (186579/1000000)⟩, ⟨148, true, (207521/1000000)⟩, ⟨248, true, (118807/1000000)⟩, ⟨346, true, (65197/500000)⟩, ⟨358, true, (61081/500000)⟩, ⟨126, true, (13453/100000)⟩, ⟨29, true, (52197/500000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨359, false, (185137/250000)⟩, ⟨135, false, (86473/100000)⟩, ⟨349, false, (19646949461/25000000000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨245, false, (64601414469/100000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨58, false, (874477/1000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨48, false, (687509/1000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨24, false, (6067950977/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨34, true, (67736184653/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 22, 24, 26, 28, 29, 31, 32, 33, 35, 38, 47, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 124, 125, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [47, 2, 81, 83, 33, 23, 21], ⟨69, true, (170347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 3, 82, 84, 83, 20], ⟨269, true, (75451/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 17, 34, 85, 87, 79, 76], ⟨368, true, (28239/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [47, 65, 83, 35, 23, 75, 73], ⟨456, true, (13793/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [48, 66, 84, 36, 9, 72, 7], ⟨467, true, (65473/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [49, 67, 85, 37, 87, 72, 21], ⟨469, true, (332251/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [50, 68, 86, 38, 32, 67, 66], ⟨679, true, (19677/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 22, 82, 37, 101, 100, 99], ⟨26, true, (116991/1000000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (116991/1000000)⟩, ⟨679, true, (19677/200000)⟩, ⟨469, true, (332251/1000000)⟩, ⟨467, true, (65473/500000)⟩, ⟨456, true, (13793/100000)⟩, ⟨368, true, (28239/250000)⟩, ⟨269, true, (75451/500000)⟩, ⟨69, true, (170347/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 71, 32, 35, 22, 30, 95], ⟨17, true, (38011/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 18, 82, 84, 85, 27], ⟨356, true, (5131/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [49, 19, 83, 85, 87, 38, 26], ⟨468, true, (28733/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [50, 20, 84, 86, 52, 75], ⟨156, false, (18513/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 77, 80, 83, 103, 102, 26], ⟨37, true, (89667/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 74, 79, 81, 102, 14, 12], ⟨67, true, (5993/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [51, 75, 80, 82, 27, 53], ⟨137, false, (557347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [51, 75, 81, 18, 70, 64], ⟨78, false, (360541/500000)⟩⟩]
def state10 : List Endpoint := [⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨67, true, (5993/50000)⟩, ⟨37, true, (89667/250000)⟩, ⟨156, false, (18513/31250)⟩, ⟨468, true, (28733/200000)⟩, ⟨356, true, (5131/31250)⟩, ⟨17, true, (38011/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 26, 27, 81, 47, 90, 13], ⟨378, true, (144079/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 77, 80, 24, 93, 91, 34], ⟨137, true, (170493/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 78, 81, 25, 8, 15, 91], ⟨367, true, (169/1600)⟩⟩, ⟨.polynomial 58, [101, 78], ⟨49, true, (367679/1000000)⟩⟩, ⟨.polynomial 59, [24, 13], ⟨249, true, (352497/500000)⟩⟩, ⟨.polynomial 60, [2, 32], ⟨135, true, (716927/1000000)⟩⟩, ⟨.polynomial 61, [14, 111, 105], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 62, [112, 109, 12], ⟨48, true, (65933/200000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (65933/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (716927/1000000)⟩, ⟨249, true, (352497/500000)⟩, ⟨49, true, (367679/1000000)⟩, ⟨367, true, (169/1600)⟩, ⟨137, true, (170493/500000)⟩, ⟨378, true, (144079/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨48, true, (65933/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (716927/1000000)⟩, ⟨249, true, (352497/500000)⟩, ⟨49, true, (367679/1000000)⟩, ⟨137, true, (170493/500000)⟩, ⟨378, true, (144079/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨67, true, (5993/50000)⟩, ⟨37, true, (89667/250000)⟩, ⟨468, true, (28733/200000)⟩, ⟨356, true, (5131/31250)⟩, ⟨17, true, (38011/250000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (332251/1000000)⟩, ⟨467, true, (65473/500000)⟩, ⟨456, true, (13793/100000)⟩, ⟨368, true, (28239/250000)⟩, ⟨269, true, (75451/500000)⟩, ⟨678, true, (30581/250000)⟩, ⟨16, true, (37543/250000)⟩, ⟨478, true, (30411/200000)⟩, ⟨236, true, (7397/62500)⟩, ⟨347, true, (43129/200000)⟩, ⟨169, true, (70959/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (73331/250000)⟩, ⟨359, true, (404853/1000000)⟩, ⟨379, true, (62637/500000)⟩, ⟨689, true, (72481/500000)⟩, ⟨248, true, (118807/1000000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨349, false, (19646949461/25000000000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨245, false, (64601414469/100000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨58, false, (874477/1000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 30, 32, 33, 36, 37, 38, 42, 48, 49, 53, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [81, 13, 61], ⟨15, true, (84511/250000)⟩⟩, ⟨.polynomial 64, [22, 80, 59], ⟨18, true, (84043/250000)⟩⟩, ⟨.polynomial 65, [11, 81, 22], ⟨78, true, (20949/62500)⟩⟩, ⟨.polynomial 66, [26, 22, 72], ⟨239, true, (181127/500000)⟩⟩, ⟨.polynomial 0, [80, 79, 21], ⟨245, true, (32393/100000)⟩⟩, ⟨.polynomial 67, [79, 24, 36], ⟨289, true, (6076/15625)⟩⟩, ⟨.polynomial 1, [30, 36, 68], ⟨349, true, (433919/1000000)⟩⟩, ⟨.polynomial 68, [77, 25, 65], ⟨138, true, (74739/250000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (74739/250000)⟩, ⟨349, true, (433919/1000000)⟩, ⟨289, true, (6076/15625)⟩, ⟨245, true, (32393/100000)⟩, ⟨239, true, (181127/500000)⟩, ⟨78, true, (20949/62500)⟩, ⟨18, true, (84043/250000)⟩, ⟨15, true, (84511/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [78, 77, 33], ⟨139, true, (163959/500000)⟩⟩, ⟨.polynomial 70, [31, 71, 65], ⟨489, true, (67611/200000)⟩⟩, ⟨.polynomial 5, [88, 13, 6, 42, 51], ⟨234, true, (124001/1000000)⟩⟩, ⟨.polynomial 71, [94, 81, 39, 23, 50], ⟨36, true, (60393/500000)⟩⟩, ⟨.polynomial 8, [85, 4, 83, 14, 39], ⟨358, true, (148563/1000000)⟩⟩, ⟨.polynomial 10, [84, 4, 6, 5, 40], ⟨389, true, (222217/1000000)⟩⟩, ⟨.polynomial 11, [16, 83, 43, 84, 52], ⟨356, true, (167617/1000000)⟩⟩, ⟨.polynomial 12, [4, 5, 18, 86, 55], ⟨248, true, (2137/15625)⟩⟩]
def state13 : List Endpoint := [⟨248, true, (2137/15625)⟩, ⟨356, true, (167617/1000000)⟩, ⟨389, true, (222217/1000000)⟩, ⟨358, true, (148563/1000000)⟩, ⟨36, true, (60393/500000)⟩, ⟨234, true, (124001/1000000)⟩, ⟨489, true, (67611/200000)⟩, ⟨139, true, (163959/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [93, 6, 0, 79, 59], ⟨148, true, (49733/200000)⟩⟩, ⟨.polynomial 73, [100, 85, 16, 90, 56], ⟨45, true, (248153/1000000)⟩⟩, ⟨.polynomial 14, [101, 79, 99, 20, 69], ⟨357, true, (11867/62500)⟩⟩, ⟨.polynomial 74, [47, 80, 18, 24, 58], ⟨17, true, (82423/500000)⟩⟩, ⟨.polynomial 18, [23, 76, 14, 82, 55], ⟨279, true, (158079/1000000)⟩⟩, ⟨.polynomial 20, [94, 1, 89, 31, 93, 102, 60], ⟨47, true, (194373/1000000)⟩⟩, ⟨.polynomial 75, [24, 36, 21, 45, 50, 97, 76], ⟨126, true, (174807/1000000)⟩⟩, ⟨.polynomial 76, [89, 46, 10, 99, 94, 98, 49], ⟨268, true, (21877/200000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (21877/200000)⟩, ⟨126, true, (174807/1000000)⟩, ⟨47, true, (194373/1000000)⟩, ⟨279, true, (158079/1000000)⟩, ⟨17, true, (82423/500000)⟩, ⟨357, true, (11867/62500)⟩, ⟨45, true, (248153/1000000)⟩, ⟨148, true, (49733/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [6, 94, 41, 52, 106, 26, 51], ⟨56, true, (180597/1000000)⟩⟩, ⟨.polynomial 78, [7, 17, 91, 53, 25, 27, 52], ⟨58, true, (117133/250000)⟩⟩, ⟨.polynomial 79, [108, 31, 42, 54, 4, 96, 53], ⟨67, true, (122327/1000000)⟩⟩, ⟨.polynomial 80, [109, 18, 42, 55, 31, 97, 54], ⟨69, true, (56223/250000)⟩⟩, ⟨.polynomial 81, [12, 97, 18, 51, 31, 46, 69], ⟨346, true, (151129/1000000)⟩⟩, ⟨.polynomial 25, [24, 98, 104, 22, 105, 58, 75], ⟨456, true, (29203/200000)⟩⟩, ⟨.polynomial 82, [32, 112, 29, 1, 58, 0, 84], ⟨146, true, (185713/1000000)⟩⟩, ⟨.polynomial 83, [112, 21, 28, 96, 5, 93, 83], ⟨578, true, (127819/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (127819/1000000)⟩, ⟨146, true, (185713/1000000)⟩, ⟨456, true, (29203/200000)⟩, ⟨346, true, (151129/1000000)⟩, ⟨69, true, (56223/250000)⟩, ⟨67, true, (122327/1000000)⟩, ⟨58, true, (117133/250000)⟩, ⟨56, true, (180597/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [105, 90, 100, 50, 34, 43, 59], ⟨568, true, (204011/1000000)⟩⟩, ⟨.polynomial 85, [16, 102, 25, 48, 104, 58, 60], ⟨689, true, (37629/200000)⟩⟩, ⟨.polynomial 35, [117, 91, 33, 64, 62, 93, 73], ⟨79, true, (14561/100000)⟩⟩, ⟨.polynomial 36, [37, 91, 27, 94, 22, 92, 69], ⟨379, true, (333/2500)⟩⟩, ⟨.polynomial 86, [24, 118, 7], ⟨34, true, (72983/200000)⟩⟩, ⟨.polynomial 38, [15, 2, 99], ⟨49, true, (432983/1000000)⟩⟩, ⟨.polynomial 39, [119, 18, 99], ⟨15, true, (175423/500000)⟩⟩, ⟨.polynomial 87, [14, 118, 6], ⟨58, true, (59701/125000)⟩⟩]
def state16 : List Endpoint := [⟨58, true, (59701/125000)⟩, ⟨15, true, (175423/500000)⟩, ⟨49, true, (432983/1000000)⟩, ⟨34, true, (72983/200000)⟩, ⟨379, true, (333/2500)⟩, ⟨79, true, (14561/100000)⟩, ⟨689, true, (37629/200000)⟩, ⟨568, true, (204011/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨58, true, (59701/125000)⟩, ⟨15, true, (175423/500000)⟩, ⟨49, true, (432983/1000000)⟩, ⟨34, true, (72983/200000)⟩, ⟨379, true, (333/2500)⟩, ⟨79, true, (14561/100000)⟩, ⟨689, true, (37629/200000)⟩, ⟨578, true, (127819/1000000)⟩, ⟨146, true, (185713/1000000)⟩, ⟨456, true, (29203/200000)⟩, ⟨346, true, (151129/1000000)⟩, ⟨69, true, (56223/250000)⟩, ⟨67, true, (122327/1000000)⟩, ⟨56, true, (180597/1000000)⟩, ⟨268, true, (21877/200000)⟩, ⟨126, true, (174807/1000000)⟩, ⟨279, true, (158079/1000000)⟩, ⟨17, true, (82423/500000)⟩, ⟨357, true, (11867/62500)⟩, ⟨356, true, (167617/1000000)⟩, ⟨389, true, (222217/1000000)⟩, ⟨358, true, (148563/1000000)⟩, ⟨36, true, (60393/500000)⟩, ⟨489, true, (67611/200000)⟩, ⟨139, true, (163959/500000)⟩, ⟨138, true, (74739/250000)⟩, ⟨18, true, (84043/250000)⟩, ⟨48, true, (65933/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (716927/1000000)⟩, ⟨249, true, (352497/500000)⟩, ⟨137, true, (170493/500000)⟩, ⟨378, true, (144079/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (332251/1000000)⟩, ⟨678, true, (30581/250000)⟩, ⟨236, true, (7397/62500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨245, false, (64601414469/100000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨58, false, (874477/1000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28, 30, 31, 32, 38, 40, 41, 42, 43, 45, 46, 47, 48, 54, 55, 60, 63, 67, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [12, 84, 37], ⟨78, true, (337651/1000000)⟩⟩, ⟨.polynomial 89, [85, 12, 7], ⟨89, true, (506037/1000000)⟩⟩, ⟨.polynomial 41, [40, 82, 21], ⟨235, true, (378969/1000000)⟩⟩, ⟨.polynomial 42, [84, 83, 12], ⟨245, true, (66403/200000)⟩⟩, ⟨.polynomial 45, [22, 8, 69], ⟨359, true, (52009/125000)⟩⟩, ⟨.polynomial 51, [12, 70, 67], ⟨589, true, (313819/1000000)⟩⟩, ⟨.polynomial 90, [3, 57], ⟨234, true, (139653/1000000)⟩⟩, ⟨.polynomial 55, [8], ⟨13, true, (175423/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (175423/500000)⟩, ⟨234, true, (139653/1000000)⟩, ⟨589, true, (313819/1000000)⟩, ⟨359, true, (52009/125000)⟩, ⟨245, true, (66403/200000)⟩, ⟨235, true, (378969/1000000)⟩, ⟨89, true, (506037/1000000)⟩, ⟨78, true, (337651/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [37], ⟨345, false, (283073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 19, 96, 31, 10, 38, 83], ⟨156, true, (69377/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 20, 97, 32, 96, 28, 83], ⟨567, true, (20971/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [72, 21, 98, 33, 96, 35, 80], ⟨169, true, (37829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 87, 23, 34, 39, 89, 35], ⟨468, true, (19567/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [72, 88, 24, 35, 13, 34, 7], ⟨568, true, (210809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 89, 25, 36, 13, 46, 76], ⟨678, true, (8447/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 82, 32, 101, 50, 95, 30], ⟨267, true, (108193/1000000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (108193/1000000)⟩, ⟨678, true, (8447/62500)⟩, ⟨568, true, (210809/1000000)⟩, ⟨468, true, (19567/125000)⟩, ⟨169, true, (37829/250000)⟩, ⟨567, true, (20971/200000)⟩, ⟨156, true, (69377/200000)⟩, ⟨345, false, (283073/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 83, 33, 102, 19, 95, 94], ⟨347, true, (54853/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 3, 101, 30, 107, 14, 100], ⟨236, true, (30853/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 83, 23, 104, 46, 14, 48], ⟨247, true, (22953/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [74, 84, 24, 105, 106, 28, 55], ⟨467, true, (69639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [75, 85, 25, 106, 47, 92, 43], ⟨478, true, (162179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 29, 36, 102, 104, 98, 46], ⟨368, true, (115097/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 86, 36, 37, 52, 91, 45], ⟨469, true, (339741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [71, 87, 37, 38, 39, 86, 85], ⟨679, true, (100361/1000000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (100361/1000000)⟩, ⟨469, true, (339741/1000000)⟩, ⟨368, true, (115097/1000000)⟩, ⟨478, true, (162179/1000000)⟩, ⟨467, true, (69639/500000)⟩, ⟨247, true, (22953/62500)⟩, ⟨236, true, (30853/250000)⟩, ⟨347, true, (54853/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [63, 32, 100, 34, 114, 52, 113], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [71, 15, 101, 44, 16, 69], ⟨456, false, (181681/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [72, 93, 57, 44, 18, 27], ⟨17, true, (2201/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [73, 94, 58, 45, 18, 66], ⟨347, false, (117693/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 16, 103, 104, 57, 23], ⟨356, true, (84647/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 96, 99, 102, 32, 117, 21], ⟨37, true, (399947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 93, 98, 100, 57, 56, 28], ⟨78, true, (366181/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 94, 99, 101, 108, 56, 51], ⟨378, true, (6397/40000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (6397/40000)⟩, ⟨78, true, (366181/1000000)⟩, ⟨37, true, (399947/1000000)⟩, ⟨356, true, (84647/500000)⟩, ⟨347, false, (117693/250000)⟩, ⟨17, true, (2201/12500)⟩, ⟨456, false, (181681/500000)⟩, ⟨26, true, (60043/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨378, true, (6397/40000)⟩, ⟨78, true, (366181/1000000)⟩, ⟨37, true, (399947/1000000)⟩, ⟨356, true, (84647/500000)⟩, ⟨347, false, (117693/250000)⟩, ⟨17, true, (2201/12500)⟩, ⟨456, false, (181681/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (100361/1000000)⟩, ⟨469, true, (339741/1000000)⟩, ⟨368, true, (115097/1000000)⟩, ⟨478, true, (162179/1000000)⟩, ⟨467, true, (69639/500000)⟩, ⟨247, true, (22953/62500)⟩, ⟨236, true, (30853/250000)⟩, ⟨347, true, (54853/250000)⟩, ⟨267, true, (108193/1000000)⟩, ⟨678, true, (8447/62500)⟩, ⟨468, true, (19567/125000)⟩, ⟨169, true, (37829/250000)⟩, ⟨567, true, (20971/200000)⟩, ⟨345, false, (283073/1000000)⟩, ⟨13, true, (175423/500000)⟩, ⟨234, true, (139653/1000000)⟩, ⟨359, true, (52009/125000)⟩, ⟨245, true, (66403/200000)⟩, ⟨49, true, (432983/1000000)⟩, ⟨379, true, (333/2500)⟩, ⟨578, true, (127819/1000000)⟩, ⟨139, true, (163959/500000)⟩, ⟨138, true, (74739/250000)⟩, ⟨135, true, (716927/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 34, 36, 39, 56, 57, 61, 65, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 55, 57, 28, 31, 30, 29], ⟨137, true, (72473/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [36, 56, 58, 29, 4, 11, 68], ⟨367, true, (26657/250000)⟩⟩, ⟨.polynomial 59, [18, 10], ⟨249, true, (178851/250000)⟩⟩, ⟨.polynomial 60, [1, 23], ⟨135, true, (718333/1000000)⟩⟩, ⟨.polynomial 61, [11, 83, 77], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 62, [84, 81, 23], ⟨48, true, (42817/125000)⟩⟩, ⟨.polynomial 63, [84, 11, 65], ⟨15, true, (2263/6250)⟩⟩, ⟨.polynomial 91, [21, 23, 5], ⟨237, true, (338233/1000000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (338233/1000000)⟩, ⟨15, true, (2263/6250)⟩, ⟨48, true, (42817/125000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (718333/1000000)⟩, ⟨249, true, (178851/250000)⟩, ⟨367, true, (26657/250000)⟩, ⟨137, true, (72473/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [23, 35, 68], ⟨349, true, (111403/250000)⟩⟩, ⟨.polynomial 68, [77, 19, 65], ⟨138, true, (301097/1000000)⟩⟩, ⟨.polynomial 69, [78, 77, 29], ⟨139, true, (84329/250000)⟩⟩, ⟨.polynomial 70, [22, 71, 66], ⟨489, true, (348179/1000000)⟩⟩, ⟨.polynomial 92, [32, 69, 20], ⟨569, true, (37277/125000)⟩⟩, ⟨.polynomial 93, [35, 11, 15, 81, 46], ⟨36, true, (133857/1000000)⟩⟩, ⟨.polynomial 8, [85, 4, 83, 10, 48], ⟨358, true, (74573/500000)⟩⟩, ⟨.polynomial 10, [84, 4, 6, 5, 49], ⟨389, true, (229601/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (229601/1000000)⟩, ⟨358, true, (74573/500000)⟩, ⟨36, true, (133857/1000000)⟩, ⟨569, true, (37277/125000)⟩, ⟨489, true, (348179/1000000)⟩, ⟨139, true, (84329/250000)⟩, ⟨138, true, (301097/1000000)⟩, ⟨349, true, (111403/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [12, 83, 40, 84, 56], ⟨356, true, (5297/31250)⟩⟩, ⟨.polynomial 94, [40, 81, 42, 86, 38], ⟨248, true, (1937/12500)⟩⟩, ⟨.polynomial 72, [92, 6, 0, 79, 62], ⟨148, true, (130301/500000)⟩⟩, ⟨.polynomial 95, [32, 7, 1, 79, 63], ⟨478, true, (162453/1000000)⟩⟩, ⟨.polynomial 73, [100, 86, 13, 91, 61], ⟨45, true, (251913/1000000)⟩⟩, ⟨.polynomial 14, [101, 80, 99, 17, 71], ⟨357, true, (95037/500000)⟩⟩, ⟨.polynomial 74, [44, 81, 15, 21, 63], ⟨17, true, (94731/500000)⟩⟩, ⟨.polynomial 96, [96, 10, 95, 32, 29], ⟨269, true, (2041/12500)⟩⟩]
def state23 : List Endpoint := [⟨269, true, (2041/12500)⟩, ⟨17, true, (94731/500000)⟩, ⟨357, true, (95037/500000)⟩, ⟨45, true, (251913/1000000)⟩, ⟨478, true, (162453/1000000)⟩, ⟨148, true, (130301/500000)⟩, ⟨248, true, (1937/12500)⟩, ⟨356, true, (5297/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 97, [16, 84, 37, 51, 28], ⟨279, true, (85363/500000)⟩⟩, ⟨.polynomial 98, [24, 85, 52, 87, 29], ⟨179, true, (97897/1000000)⟩⟩, ⟨.polynomial 20, [97, 3, 92, 28, 96, 104, 67], ⟨47, true, (105771/500000)⟩⟩, ⟨.polynomial 75, [23, 34, 20, 41, 49, 99, 80], ⟨126, true, (189163/1000000)⟩⟩, ⟨.polynomial 76, [92, 42, 13, 101, 97, 100, 49], ⟨268, true, (120099/1000000)⟩⟩, ⟨.polynomial 78, [8, 19, 93, 51, 23, 25, 63], ⟨58, true, (19669/40000)⟩⟩, ⟨.polynomial 79, [109, 29, 42, 52, 3, 98, 64], ⟨67, true, (709/5000)⟩⟩, ⟨.polynomial 80, [110, 20, 40, 53, 57, 99, 65], ⟨69, true, (6617/25000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (6617/25000)⟩, ⟨67, true, (709/5000)⟩, ⟨58, true, (19669/40000)⟩, ⟨268, true, (120099/1000000)⟩, ⟨126, true, (189163/1000000)⟩, ⟨47, true, (105771/500000)⟩, ⟨179, true, (97897/1000000)⟩, ⟨279, true, (85363/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 81, [14, 99, 20, 46, 29, 42, 74], ⟨346, true, (39883/250000)⟩⟩, ⟨.polynomial 25, [58, 100, 105, 24, 106, 57, 79], ⟨456, true, (149907/1000000)⟩⟩, ⟨.polynomial 82, [30, 113, 27, 1, 56, 0, 87], ⟨146, true, (51219/250000)⟩⟩, ⟨.polynomial 83, [113, 23, 36, 98, 5, 95, 86], ⟨578, true, (135019/1000000)⟩⟩, ⟨.polynomial 85, [17, 103, 26, 45, 105, 55, 70], ⟨689, true, (195011/1000000)⟩⟩, ⟨.polynomial 35, [117, 11, 30, 64, 59, 94, 78], ⟨79, true, (20253/125000)⟩⟩, ⟨.polynomial 36, [34, 93, 28, 95, 23, 12, 74], ⟨379, true, (134571/1000000)⟩⟩, ⟨.polynomial 86, [25, 118, 6], ⟨34, true, (386389/1000000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (386389/1000000)⟩, ⟨379, true, (134571/1000000)⟩, ⟨79, true, (20253/125000)⟩, ⟨689, true, (195011/1000000)⟩, ⟨578, true, (135019/1000000)⟩, ⟨146, true, (51219/250000)⟩, ⟨456, true, (149907/1000000)⟩, ⟨346, true, (39883/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨34, true, (386389/1000000)⟩, ⟨379, true, (134571/1000000)⟩, ⟨79, true, (20253/125000)⟩, ⟨689, true, (195011/1000000)⟩, ⟨578, true, (135019/1000000)⟩, ⟨146, true, (51219/250000)⟩, ⟨456, true, (149907/1000000)⟩, ⟨346, true, (39883/250000)⟩, ⟨69, true, (6617/25000)⟩, ⟨67, true, (709/5000)⟩, ⟨268, true, (120099/1000000)⟩, ⟨126, true, (189163/1000000)⟩, ⟨47, true, (105771/500000)⟩, ⟨179, true, (97897/1000000)⟩, ⟨279, true, (85363/500000)⟩, ⟨269, true, (2041/12500)⟩, ⟨17, true, (94731/500000)⟩, ⟨357, true, (95037/500000)⟩, ⟨478, true, (162453/1000000)⟩, ⟨248, true, (1937/12500)⟩, ⟨356, true, (5297/31250)⟩, ⟨389, true, (229601/1000000)⟩, ⟨36, true, (133857/1000000)⟩, ⟨139, true, (84329/250000)⟩, ⟨138, true, (301097/1000000)⟩, ⟨237, true, (338233/1000000)⟩, ⟨48, true, (42817/125000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (718333/1000000)⟩, ⟨249, true, (178851/250000)⟩, ⟨137, true, (72473/200000)⟩, ⟨378, true, (6397/40000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (339741/1000000)⟩, ⟨678, true, (8447/62500)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 29, 30, 32, 34, 35, 36, 37, 39, 40, 47, 49, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [12, 2, 63], ⟨49, true, (233283/500000)⟩⟩, ⟨.polynomial 39, [80, 17, 63], ⟨15, true, (187731/500000)⟩⟩, ⟨.polynomial 88, [11, 79, 36], ⟨78, true, (11561/31250)⟩⟩, ⟨.polynomial 89, [80, 11, 6], ⟨89, true, (552691/1000000)⟩⟩, ⟨.polynomial 42, [78, 77, 10], ⟨245, true, (335907/1000000)⟩⟩, ⟨.polynomial 45, [22, 6, 65], ⟨359, true, (83529/200000)⟩⟩, ⟨.polynomial 99, [70, 69, 19], ⟨149, true, (283897/1000000)⟩⟩, ⟨.polynomial 49, [25, 70, 65], ⟨489, true, (348453/1000000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (348453/1000000)⟩, ⟨149, true, (283897/1000000)⟩, ⟨359, true, (83529/200000)⟩, ⟨245, true, (335907/1000000)⟩, ⟨89, true, (552691/1000000)⟩, ⟨78, true, (11561/31250)⟩, ⟨15, true, (187731/500000)⟩, ⟨49, true, (233283/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [6], ⟨13, true, (187731/500000)⟩⟩, ⟨.polynomial 57, [37], ⟨345, false, (281667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [67, 17, 90, 32, 8, 38, 77], ⟨156, true, (17651/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 18, 91, 33, 90, 28, 77], ⟨567, true, (1311/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [69, 19, 92, 34, 90, 35, 5], ⟨169, true, (9783/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 81, 21, 35, 39, 83, 5], ⟨468, true, (81833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [69, 82, 22, 36, 11, 45, 72], ⟨678, true, (36629/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 77, 31, 94, 47, 88, 26], ⟨267, true, (110699/1000000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (110699/1000000)⟩, ⟨678, true, (36629/250000)⟩, ⟨468, true, (81833/500000)⟩, ⟨169, true, (9783/62500)⟩, ⟨567, true, (1311/12500)⟩, ⟨156, true, (17651/50000)⟩, ⟨345, false, (281667/1000000)⟩, ⟨13, true, (187731/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 78, 32, 95, 16, 88, 87], ⟨347, true, (6953/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 77, 19, 96, 44, 12, 46], ⟨247, true, (46541/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [70, 78, 20, 97, 98, 24, 51], ⟨467, true, (8917/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [71, 79, 21, 98, 45, 84, 11], ⟨478, true, (2069/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [55, 5, 97, 29, 103, 45, 96], ⟨236, true, (31157/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 26, 32, 95, 97, 91, 45], ⟨368, true, (115327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 85, 36, 4, 69], ⟨279, false, (41049/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [69, 82, 33, 34, 52, 16, 15], ⟨469, true, (173779/500000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (173779/500000)⟩, ⟨279, false, (41049/100000)⟩, ⟨368, true, (115327/1000000)⟩, ⟨236, true, (31157/250000)⟩, ⟨478, true, (2069/12500)⟩, ⟨467, true, (8917/62500)⟩, ⟨247, true, (46541/125000)⟩, ⟨347, true, (6953/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [70, 83, 34, 35, 38, 37, 82], ⟨679, true, (102507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 30, 94, 32, 108, 52, 107], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [70, 15, 95, 46, 16, 68], ⟨456, false, (361189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [71, 89, 57, 44, 18, 25], ⟨17, true, (197717/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [72, 90, 58, 45, 18, 65], ⟨347, false, (114839/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [72, 16, 97, 98, 57, 23], ⟨356, true, (169739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 92, 94, 96, 30, 111, 21], ⟨37, true, (83897/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [72, 44, 94, 95, 101, 55, 52], ⟨378, true, (161827/1000000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (161827/1000000)⟩, ⟨37, true, (83897/200000)⟩, ⟨356, true, (169739/1000000)⟩, ⟨347, false, (114839/250000)⟩, ⟨17, true, (197717/1000000)⟩, ⟨456, false, (361189/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (102507/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 90, 92, 36, 60, 56, 55], ⟨137, true, (183087/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 91, 93, 37, 3, 11, 101], ⟨367, true, (53361/500000)⟩⟩, ⟨.polynomial 59, [18, 9], ⟨249, true, (90007/125000)⟩⟩, ⟨.polynomial 60, [1, 23], ⟨135, true, (179613/250000)⟩⟩, ⟨.polynomial 61, [10, 116, 110], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 62, [117, 114, 23], ⟨48, true, (174833/500000)⟩⟩, ⟨.polynomial 63, [117, 10, 100], ⟨15, true, (383717/1000000)⟩⟩, ⟨.polynomial 91, [18, 23, 5], ⟨237, true, (342049/1000000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (342049/1000000)⟩, ⟨15, true, (383717/1000000)⟩, ⟨48, true, (174833/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (179613/250000)⟩, ⟨249, true, (90007/125000)⟩, ⟨367, true, (53361/500000)⟩, ⟨137, true, (183087/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨237, true, (342049/1000000)⟩, ⟨15, true, (383717/1000000)⟩, ⟨48, true, (174833/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (179613/250000)⟩, ⟨249, true, (90007/125000)⟩, ⟨367, true, (53361/500000)⟩, ⟨137, true, (183087/500000)⟩, ⟨378, true, (161827/1000000)⟩, ⟨37, true, (83897/200000)⟩, ⟨347, false, (114839/250000)⟩, ⟨456, false, (361189/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (102507/1000000)⟩, ⟨469, true, (173779/500000)⟩, ⟨279, false, (41049/100000)⟩, ⟨368, true, (115327/1000000)⟩, ⟨236, true, (31157/250000)⟩, ⟨478, true, (2069/12500)⟩, ⟨467, true, (8917/62500)⟩, ⟨247, true, (46541/125000)⟩, ⟨347, true, (6953/31250)⟩, ⟨267, true, (110699/1000000)⟩, ⟨678, true, (36629/250000)⟩, ⟨169, true, (9783/62500)⟩, ⟨567, true, (1311/12500)⟩, ⟨156, true, (17651/50000)⟩, ⟨345, false, (281667/1000000)⟩, ⟨13, true, (187731/500000)⟩, ⟨149, true, (283897/1000000)⟩, ⟨359, true, (83529/200000)⟩, ⟨245, true, (335907/1000000)⟩, ⟨89, true, (552691/1000000)⟩, ⟨49, true, (233283/500000)⟩, ⟨379, true, (134571/1000000)⟩, ⟨456, true, (149907/1000000)⟩, ⟨268, true, (120099/1000000)⟩, ⟨269, true, (2041/12500)⟩, ⟨248, true, (1937/12500)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 39, 41, 46, 50, 55, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [17, 37, 72], ⟨239, true, (95227/250000)⟩⟩, ⟨.polynomial 100, [23, 37, 24], ⟨278, true, (188657/500000)⟩⟩, ⟨.polynomial 1, [23, 36, 69], ⟨349, true, (450067/1000000)⟩⟩, ⟨.polynomial 68, [76, 19, 66], ⟨138, true, (301327/1000000)⟩⟩, ⟨.polynomial 69, [77, 76, 28], ⟨139, true, (5352/15625)⟩⟩, ⟨.polynomial 70, [23, 72, 67], ⟨489, true, (2197/6250)⟩⟩, ⟨.polynomial 92, [31, 70, 19], ⟨569, true, (300387/1000000)⟩⟩, ⟨.polynomial 5, [87, 12, 6, 45, 56], ⟨234, true, (71927/500000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (71927/500000)⟩, ⟨569, true, (300387/1000000)⟩, ⟨489, true, (2197/6250)⟩, ⟨139, true, (5352/15625)⟩, ⟨138, true, (301327/1000000)⟩, ⟨349, true, (450067/1000000)⟩, ⟨278, true, (188657/500000)⟩, ⟨239, true, (95227/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 93, [36, 14, 17, 81, 48], ⟨36, true, (14189/100000)⟩⟩, ⟨.polynomial 8, [85, 5, 83, 13, 50], ⟨358, true, (37301/250000)⟩⟩, ⟨.polynomial 10, [84, 5, 7, 6, 51], ⟨389, true, (116139/500000)⟩⟩, ⟨.polynomial 11, [15, 83, 41, 84, 58], ⟨356, true, (169757/1000000)⟩⟩, ⟨.polynomial 94, [4, 81, 43, 86, 39], ⟨248, true, (79203/500000)⟩⟩, ⟨.polynomial 72, [92, 7, 0, 42, 64], ⟨148, true, (66153/250000)⟩⟩, ⟨.polynomial 73, [99, 85, 15, 90, 62], ⟨45, true, (255297/1000000)⟩⟩, ⟨.polynomial 14, [100, 81, 98, 19, 72], ⟨357, true, (190091/1000000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (190091/1000000)⟩, ⟨45, true, (255297/1000000)⟩, ⟨148, true, (66153/250000)⟩, ⟨248, true, (79203/500000)⟩, ⟨356, true, (169757/1000000)⟩, ⟨389, true, (116139/500000)⟩, ⟨358, true, (37301/250000)⟩, ⟨36, true, (14189/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 101, [44, 42, 17, 89, 64], ⟨16, true, (194547/1000000)⟩⟩, ⟨.polynomial 74, [45, 83, 18, 24, 65], ⟨17, true, (101433/500000)⟩⟩, ⟨.polynomial 96, [96, 11, 95, 32, 29], ⟨269, true, (83417/500000)⟩⟩, ⟨.polynomial 97, [19, 86, 39, 53, 29], ⟨279, true, (7133/40000)⟩⟩, ⟨.polynomial 102, [40, 82, 18, 87, 35], ⟨478, true, (169837/1000000)⟩⟩, ⟨.polynomial 98, [28, 88, 55, 89, 31], ⟨179, true, (101379/1000000)⟩⟩, ⟨.polynomial 20, [98, 4, 93, 31, 97, 105, 70], ⟨47, true, (219943/1000000)⟩⟩, ⟨.polynomial 75, [27, 35, 24, 40, 51, 100, 83], ⟨126, true, (97893/500000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (97893/500000)⟩, ⟨47, true, (219943/1000000)⟩, ⟨179, true, (101379/1000000)⟩, ⟨478, true, (169837/1000000)⟩, ⟨279, true, (7133/40000)⟩, ⟨269, true, (83417/500000)⟩, ⟨17, true, (101433/500000)⟩, ⟨16, true, (194547/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [93, 41, 14, 102, 98, 101, 51], ⟨268, true, (121119/1000000)⟩⟩, ⟨.polynomial 77, [10, 98, 60, 53, 109, 29, 66], ⟨56, true, (40733/200000)⟩⟩, ⟨.polynomial 79, [110, 33, 45, 54, 3, 99, 67], ⟨67, true, (74949/500000)⟩⟩, ⟨.polynomial 80, [111, 22, 41, 55, 60, 100, 68], ⟨69, true, (142677/500000)⟩⟩, ⟨.polynomial 81, [15, 100, 22, 45, 33, 44, 77], ⟨346, true, (161657/1000000)⟩⟩, ⟨.polynomial 25, [60, 101, 106, 26, 107, 59, 82], ⟨456, true, (151153/1000000)⟩⟩, ⟨.polynomial 103, [58, 44, 25, 114, 112, 1, 89], ⟨146, true, (109189/500000)⟩⟩, ⟨.polynomial 104, [33, 95, 25, 114, 63, 101, 89], ⟨578, true, (140369/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (140369/1000000)⟩, ⟨146, true, (109189/500000)⟩, ⟨456, true, (151153/1000000)⟩, ⟨346, true, (161657/1000000)⟩, ⟨69, true, (142677/500000)⟩, ⟨67, true, (74949/500000)⟩, ⟨56, true, (40733/200000)⟩, ⟨268, true, (121119/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨578, true, (140369/1000000)⟩, ⟨146, true, (109189/500000)⟩, ⟨456, true, (151153/1000000)⟩, ⟨346, true, (161657/1000000)⟩, ⟨69, true, (142677/500000)⟩, ⟨67, true, (74949/500000)⟩, ⟨56, true, (40733/200000)⟩, ⟨268, true, (121119/1000000)⟩, ⟨126, true, (97893/500000)⟩, ⟨47, true, (219943/1000000)⟩, ⟨179, true, (101379/1000000)⟩, ⟨478, true, (169837/1000000)⟩, ⟨279, true, (7133/40000)⟩, ⟨269, true, (83417/500000)⟩, ⟨17, true, (101433/500000)⟩, ⟨16, true, (194547/1000000)⟩, ⟨357, true, (190091/1000000)⟩, ⟨148, true, (66153/250000)⟩, ⟨248, true, (79203/500000)⟩, ⟨356, true, (169757/1000000)⟩, ⟨389, true, (116139/500000)⟩, ⟨358, true, (37301/250000)⟩, ⟨36, true, (14189/100000)⟩, ⟨139, true, (5352/15625)⟩, ⟨138, true, (301327/1000000)⟩, ⟨237, true, (342049/1000000)⟩, ⟨15, true, (383717/1000000)⟩, ⟨48, true, (174833/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (179613/250000)⟩, ⟨249, true, (90007/125000)⟩, ⟨137, true, (183087/500000)⟩, ⟨378, true, (161827/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨469, true, (173779/500000)⟩, ⟨678, true, (36629/250000)⟩, ⟨169, true, (9783/62500)⟩, ⟨13, true, (187731/500000)⟩, ⟨379, true, (134571/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 32, 33, 34, 35, 36, 37, 39, 40, 44, 46, 55, 56, 60, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 85, [17, 72, 24, 34, 74, 36, 41], ⟨689, true, (24947/125000)⟩⟩, ⟨.polynomial 35, [86, 11, 27, 39, 38, 65, 49], ⟨79, true, (3421/20000)⟩⟩, ⟨.polynomial 36, [31, 64, 26, 66, 23, 12, 45], ⟨379, true, (16907/125000)⟩⟩, ⟨.polynomial 86, [25, 87, 6], ⟨34, true, (396547/1000000)⟩⟩, ⟨.polynomial 38, [13, 2, 71], ⟨49, true, (483993/1000000)⟩⟩, ⟨.polynomial 39, [88, 19, 71], ⟨15, true, (194433/500000)⟩⟩, ⟨.polynomial 40, [89, 4, 70], ⟨59, true, (7141/20000)⟩⟩, ⟨.polynomial 105, [22, 88, 70], ⟨18, true, (380547/1000000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (380547/1000000)⟩, ⟨59, true, (7141/20000)⟩, ⟨15, true, (194433/500000)⟩, ⟨49, true, (483993/1000000)⟩, ⟨34, true, (396547/1000000)⟩, ⟨379, true, (16907/125000)⟩, ⟨79, true, (3421/20000)⟩, ⟨689, true, (24947/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [13, 89, 43], ⟨78, true, (194707/500000)⟩⟩, ⟨.polynomial 89, [90, 13, 8], ⟨89, true, (57793/100000)⟩⟩, ⟨.polynomial 42, [88, 87, 12], ⟨245, true, (337153/1000000)⟩⟩, ⟨.polynomial 45, [27, 8, 75], ⟨359, true, (418347/1000000)⟩⟩, ⟨.polynomial 99, [80, 79, 22], ⟨149, true, (287379/1000000)⟩⟩, ⟨.polynomial 49, [24, 80, 75], ⟨489, true, (355837/1000000)⟩⟩, ⟨.polynomial 55, [8], ⟨13, true, (194433/500000)⟩⟩, ⟨.polynomial 57, [44], ⟨345, false, (70387/250000)⟩⟩]
def state36 : List Endpoint := [⟨345, false, (70387/250000)⟩, ⟨13, true, (194433/500000)⟩, ⟨489, true, (355837/1000000)⟩, ⟨149, true, (287379/1000000)⟩, ⟨359, true, (418347/1000000)⟩, ⟨245, true, (337153/1000000)⟩, ⟨89, true, (57793/100000)⟩, ⟨78, true, (194707/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 19, 100, 38, 10, 45, 87], ⟨156, true, (89039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 20, 101, 39, 100, 33, 87], ⟨567, true, (52441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [79, 21, 102, 40, 100, 41, 5], ⟨169, true, (79917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [78, 91, 23, 41, 46, 93, 5], ⟨468, true, (168299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [79, 92, 24, 42, 11, 52, 82], ⟨678, true, (37779/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 87, 35, 104, 54, 98, 29], ⟨267, true, (27927/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [79, 88, 36, 105, 18, 98, 97], ⟨347, true, (44791/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 87, 21, 106, 51, 12, 53], ⟨247, true, (373977/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (373977/1000000)⟩, ⟨347, true, (44791/200000)⟩, ⟨267, true, (27927/250000)⟩, ⟨678, true, (37779/250000)⟩, ⟨468, true, (168299/1000000)⟩, ⟨169, true, (79917/500000)⟩, ⟨567, true, (52441/500000)⟩, ⟨156, true, (89039/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [80, 88, 22, 107, 108, 26, 58], ⟨467, true, (36229/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [64, 4, 106, 30, 112, 50, 105], ⟨236, true, (391/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 27, 34, 104, 106, 100, 50], ⟨368, true, (115351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 94, 39, 3, 78], ⟨279, false, (408841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 91, 35, 36, 58, 15, 14], ⟨469, true, (176311/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [79, 92, 36, 37, 41, 39, 91], ⟨679, true, (20777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 31, 103, 33, 117, 58, 116], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [79, 14, 104, 50, 15, 77], ⟨456, false, (180159/500000)⟩⟩]
def state38 : List Endpoint := [⟨456, false, (180159/500000)⟩, ⟨26, true, (15067/125000)⟩, ⟨679, true, (20777/200000)⟩, ⟨469, true, (176311/500000)⟩, ⟨279, false, (408841/1000000)⟩, ⟨368, true, (115351/1000000)⟩, ⟨236, true, (391/3125)⟩, ⟨467, true, (36229/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [80, 98, 63, 48, 17, 26], ⟨17, true, (25811/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [81, 99, 64, 49, 17, 74], ⟨347, false, (45737/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [81, 15, 106, 107, 63, 22], ⟨356, true, (169861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [81, 101, 103, 105, 31, 120, 20], ⟨37, true, (107461/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [81, 46, 103, 104, 63, 28, 26], ⟨78, true, (40141/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [82, 47, 104, 105, 111, 61, 57], ⟨378, true, (20301/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 100, 102, 38, 67, 62, 61], ⟨137, true, (367719/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [81, 101, 103, 39, 4, 12, 111], ⟨367, true, (53371/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (53371/500000)⟩, ⟨137, true, (367719/1000000)⟩, ⟨378, true, (20301/125000)⟩, ⟨78, true, (40141/100000)⟩, ⟨37, true, (107461/250000)⟩, ⟨356, true, (169861/1000000)⟩, ⟨347, false, (45737/100000)⟩, ⟨17, true, (25811/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (53371/500000)⟩, ⟨137, true, (367719/1000000)⟩, ⟨378, true, (20301/125000)⟩, ⟨78, true, (40141/100000)⟩, ⟨37, true, (107461/250000)⟩, ⟨356, true, (169861/1000000)⟩, ⟨347, false, (45737/100000)⟩, ⟨17, true, (25811/125000)⟩, ⟨456, false, (180159/500000)⟩, ⟨26, true, (15067/125000)⟩, ⟨679, true, (20777/200000)⟩, ⟨469, true, (176311/500000)⟩, ⟨279, false, (408841/1000000)⟩, ⟨368, true, (115351/1000000)⟩, ⟨236, true, (391/3125)⟩, ⟨467, true, (36229/250000)⟩, ⟨247, true, (373977/1000000)⟩, ⟨347, true, (44791/200000)⟩, ⟨267, true, (27927/250000)⟩, ⟨678, true, (37779/250000)⟩, ⟨468, true, (168299/1000000)⟩, ⟨169, true, (79917/500000)⟩, ⟨567, true, (52441/500000)⟩, ⟨156, true, (89039/250000)⟩, ⟨345, false, (70387/250000)⟩, ⟨13, true, (194433/500000)⟩, ⟨489, true, (355837/1000000)⟩, ⟨149, true, (287379/1000000)⟩, ⟨359, true, (418347/1000000)⟩, ⟨245, true, (337153/1000000)⟩, ⟨89, true, (57793/100000)⟩, ⟨59, true, (7141/20000)⟩, ⟨49, true, (483993/1000000)⟩, ⟨379, true, (16907/125000)⟩, ⟨456, true, (151153/1000000)⟩, ⟨56, true, (40733/200000)⟩, ⟨268, true, (121119/1000000)⟩, ⟨269, true, (83417/500000)⟩, ⟨248, true, (79203/500000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨239, false, (185137/250000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (132838638391/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 37, 42, 46, 47, 53, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [18, 10], ⟨249, true, (722443/1000000)⟩⟩, ⟨.polynomial 60, [1, 23], ⟨135, true, (359237/500000)⟩⟩, ⟨.polynomial 61, [11, 86, 80], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 62, [87, 84, 23], ⟨48, true, (354299/1000000)⟩⟩, ⟨.polynomial 63, [87, 11, 70], ⟨15, true, (49061/125000)⟩⟩, ⟨.polynomial 106, [19, 82, 10], ⟨235, true, (387981/1000000)⟩⟩, ⟨.polynomial 91, [20, 24, 6], ⟨237, true, (34357/100000)⟩⟩, ⟨.polynomial 66, [21, 44, 79], ⟨239, true, (192477/500000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (192477/500000)⟩, ⟨237, true, (34357/100000)⟩, ⟨235, true, (387981/1000000)⟩, ⟨15, true, (49061/125000)⟩, ⟨48, true, (354299/1000000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (359237/500000)⟩, ⟨249, true, (722443/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 100, [26, 44, 27], ⟨278, true, (383943/1000000)⟩⟩, ⟨.polynomial 1, [26, 42, 76], ⟨349, true, (452211/1000000)⟩⟩, ⟨.polynomial 68, [83, 23, 73], ⟨138, true, (301351/1000000)⟩⟩, ⟨.polynomial 69, [84, 83, 32], ⟨139, true, (172917/500000)⟩⟩, ⟨.polynomial 92, [34, 76, 22], ⟨569, true, (301767/1000000)⟩⟩, ⟨.polynomial 5, [93, 12, 5, 51, 62], ⟨234, true, (73169/500000)⟩⟩, ⟨.polynomial 107, [101, 12, 39, 8, 74], ⟨123, true, (7867/31250)⟩⟩, ⟨.polynomial 93, [40, 15, 19, 88, 55], ⟨36, true, (146199/1000000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (146199/1000000)⟩, ⟨123, true, (7867/31250)⟩, ⟨234, true, (73169/500000)⟩, ⟨569, true, (301767/1000000)⟩, ⟨139, true, (172917/500000)⟩, ⟨138, true, (301351/1000000)⟩, ⟨349, true, (452211/1000000)⟩, ⟨278, true, (383943/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 8, [92, 5, 90, 14, 57], ⟨358, true, (149211/1000000)⟩⟩, ⟨.polynomial 10, [91, 5, 7, 6, 58], ⟨389, true, (46723/200000)⟩⟩, ⟨.polynomial 11, [16, 90, 46, 91, 65], ⟨356, true, (33973/200000)⟩⟩, ⟨.polynomial 94, [5, 88, 48, 93, 43], ⟨248, true, (31941/200000)⟩⟩, ⟨.polynomial 72, [99, 46, 0, 47, 71], ⟨148, true, (4192/15625)⟩⟩, ⟨.polynomial 73, [106, 92, 16, 97, 69], ⟨45, true, (256669/1000000)⟩⟩, ⟨.polynomial 14, [107, 88, 105, 20, 79], ⟨357, true, (95047/500000)⟩⟩, ⟨.polynomial 108, [48, 94, 18, 98, 71], ⟨14, true, (43571/125000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (43571/125000)⟩, ⟨357, true, (95047/500000)⟩, ⟨45, true, (256669/1000000)⟩, ⟨148, true, (4192/15625)⟩, ⟨248, true, (31941/200000)⟩, ⟨356, true, (33973/200000)⟩, ⟨389, true, (46723/200000)⟩, ⟨358, true, (149211/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 101, [49, 47, 19, 97, 72], ⟨16, true, (202373/1000000)⟩⟩, ⟨.polynomial 74, [50, 91, 20, 26, 73], ⟨17, true, (208723/1000000)⟩⟩, ⟨.polynomial 96, [104, 13, 103, 37, 34], ⟨269, true, (168901/1000000)⟩⟩, ⟨.polynomial 97, [20, 94, 43, 60, 33], ⟨279, true, (90227/500000)⟩⟩, ⟨.polynomial 102, [44, 90, 19, 95, 40], ⟨478, true, (34481/200000)⟩⟩, ⟨.polynomial 98, [30, 96, 62, 97, 35], ⟨179, true, (102273/1000000)⟩⟩, ⟨.polynomial 109, [103, 61, 102, 25, 18, 65, 90], ⟨169, true, (162063/1000000)⟩⟩, ⟨.polynomial 20, [107, 5, 102, 35, 106, 114, 79], ⟨47, true, (224201/1000000)⟩⟩]
def state43 : List Endpoint := [⟨47, true, (224201/1000000)⟩, ⟨169, true, (162063/1000000)⟩, ⟨179, true, (102273/1000000)⟩, ⟨478, true, (34481/200000)⟩, ⟨279, true, (90227/500000)⟩, ⟨269, true, (168901/1000000)⟩, ⟨17, true, (208723/1000000)⟩, ⟨16, true, (202373/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 75, [30, 41, 27, 46, 57, 109, 92], ⟨126, true, (198761/1000000)⟩⟩, ⟨.polynomial 76, [102, 47, 16, 111, 107, 110, 57], ⟨268, true, (24267/200000)⟩⟩, ⟨.polynomial 110, [31, 107, 112, 59, 118, 19, 75], ⟨26, true, (12217/100000)⟩⟩, ⟨.polynomial 77, [13, 108, 69, 60, 119, 33, 76], ⟨56, true, (25913/125000)⟩⟩, ⟨.polynomial 79, [120, 37, 51, 61, 4, 109, 77], ⟨67, true, (154509/1000000)⟩⟩, ⟨.polynomial 80, [121, 25, 48, 62, 69, 110, 78], ⟨69, true, (297221/1000000)⟩⟩, ⟨.polynomial 81, [18, 110, 64, 52, 37, 51, 87], ⟨346, true, (2546/15625)⟩⟩, ⟨.polynomial 25, [68, 111, 116, 29, 117, 67, 92], ⟨456, true, (151667/1000000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (151667/1000000)⟩, ⟨346, true, (2546/15625)⟩, ⟨69, true, (297221/1000000)⟩, ⟨67, true, (154509/1000000)⟩, ⟨56, true, (25913/125000)⟩, ⟨26, true, (12217/100000)⟩, ⟨268, true, (24267/200000)⟩, ⟨126, true, (198761/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (151667/1000000)⟩, ⟨346, true, (2546/15625)⟩, ⟨69, true, (297221/1000000)⟩, ⟨67, true, (154509/1000000)⟩, ⟨56, true, (25913/125000)⟩, ⟨26, true, (12217/100000)⟩, ⟨268, true, (24267/200000)⟩, ⟨126, true, (198761/1000000)⟩, ⟨47, true, (224201/1000000)⟩, ⟨169, true, (162063/1000000)⟩, ⟨179, true, (102273/1000000)⟩, ⟨478, true, (34481/200000)⟩, ⟨279, true, (90227/500000)⟩, ⟨269, true, (168901/1000000)⟩, ⟨17, true, (208723/1000000)⟩, ⟨16, true, (202373/1000000)⟩, ⟨14, true, (43571/125000)⟩, ⟨357, true, (95047/500000)⟩, ⟨148, true, (4192/15625)⟩, ⟨248, true, (31941/200000)⟩, ⟨356, true, (33973/200000)⟩, ⟨389, true, (46723/200000)⟩, ⟨358, true, (149211/1000000)⟩, ⟨36, true, (146199/1000000)⟩, ⟨139, true, (172917/500000)⟩, ⟨138, true, (301351/1000000)⟩, ⟨237, true, (34357/100000)⟩, ⟨15, true, (49061/125000)⟩, ⟨48, true, (354299/1000000)⟩, ⟨135, true, (359237/500000)⟩, ⟨249, true, (722443/1000000)⟩, ⟨137, true, (367719/1000000)⟩, ⟨378, true, (20301/125000)⟩, ⟨78, true, (40141/100000)⟩, ⟨469, true, (176311/500000)⟩, ⟨13, true, (194433/500000)⟩, ⟨489, true, (355837/1000000)⟩, ⟨89, true, (57793/100000)⟩, ⟨379, true, (16907/125000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨124, false, (433398795601/500000000000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 28, 29, 33, 35, 36, 38, 39, 41, 42, 43, 51, 65, 66, 70, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 103, [35, 34, 24, 82, 80, 1, 58], ⟨146, true, (28383/125000)⟩⟩, ⟨.polynomial 104, [29, 64, 37, 82, 38, 70, 58], ⟨578, true, (36049/250000)⟩⟩, ⟨.polynomial 85, [20, 73, 27, 36, 75, 11, 43], ⟨689, true, (50723/250000)⟩⟩, ⟨.polynomial 35, [86, 13, 30, 41, 38, 66, 51], ⟨79, true, (174793/1000000)⟩⟩, ⟨.polynomial 36, [33, 65, 29, 67, 26, 14, 47], ⟨379, true, (135427/1000000)⟩⟩, ⟨.polynomial 111, [10, 87, 82], ⟨24, true, (30817/100000)⟩⟩, ⟨.polynomial 86, [29, 88, 7], ⟨34, true, (402143/1000000)⟩⟩, ⟨.polynomial 38, [15, 3, 73], ⟨49, true, (245997/500000)⟩⟩]
def state45 : List Endpoint := [⟨49, true, (245997/500000)⟩, ⟨34, true, (402143/1000000)⟩, ⟨24, true, (30817/100000)⟩, ⟨379, true, (135427/1000000)⟩, ⟨79, true, (174793/1000000)⟩, ⟨689, true, (50723/250000)⟩, ⟨578, true, (36049/250000)⟩, ⟨146, true, (28383/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [89, 22, 73], ⟨15, true, (394723/1000000)⟩⟩, ⟨.polynomial 40, [90, 5, 72], ⟨59, true, (360793/1000000)⟩⟩, ⟨.polynomial 105, [25, 89, 72], ⟨18, true, (388373/1000000)⟩⟩, ⟨.polynomial 89, [90, 13, 8], ⟨89, true, (593113/1000000)⟩⟩, ⟨.polynomial 42, [89, 88, 12], ⟨245, true, (337667/1000000)⟩⟩, ⟨.polynomial 45, [30, 8, 76], ⟨359, true, (418521/1000000)⟩⟩, ⟨.polynomial 47, [86, 85, 23], ⟨139, true, (348063/1000000)⟩⟩, ⟨.polynomial 99, [82, 81, 25], ⟨149, true, (288273/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (288273/1000000)⟩, ⟨139, true, (348063/1000000)⟩, ⟨359, true, (418521/1000000)⟩, ⟨245, true, (337667/1000000)⟩, ⟨89, true, (593113/1000000)⟩, ⟨18, true, (388373/1000000)⟩, ⟨59, true, (360793/1000000)⟩, ⟨15, true, (394723/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [27, 82, 77], ⟨489, true, (71681/200000)⟩⟩, ⟨.polynomial 51, [15, 80, 78], ⟨589, true, (82549/250000)⟩⟩, ⟨.polynomial 55, [9], ⟨13, true, (394723/1000000)⟩⟩, ⟨.polynomial 57, [48], ⟨345, false, (140763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 21, 102, 43, 11, 49, 90], ⟨156, true, (357601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 22, 103, 44, 102, 38, 90], ⟨567, true, (104883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 93, 24, 45, 50, 95, 5], ⟨468, true, (85343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [81, 94, 25, 46, 56, 55, 84], ⟨678, true, (153707/1000000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (153707/1000000)⟩, ⟨468, true, (85343/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨156, true, (357601/1000000)⟩, ⟨345, false, (140763/500000)⟩, ⟨13, true, (394723/1000000)⟩, ⟨589, true, (82549/250000)⟩, ⟨489, true, (71681/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 89, 38, 105, 29, 100, 31], ⟨267, true, (112377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 90, 39, 106, 18, 100, 99], ⟨347, true, (112379/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [81, 89, 22, 107, 20, 13, 56], ⟨247, true, (46953/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [82, 90, 23, 108, 109, 27, 61], ⟨467, true, (73059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [82, 90, 107, 43, 24, 38, 89], ⟨679, true, (26077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [68, 5, 108, 32, 114, 55, 107], ⟨236, true, (31329/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 29, 37, 107, 108, 103, 55], ⟨368, true, (57677/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [82, 97, 43, 4, 82], ⟨279, false, (203597/500000)⟩⟩]
def state48 : List Endpoint := [⟨279, false, (203597/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨236, true, (31329/250000)⟩, ⟨679, true, (26077/250000)⟩, ⟨467, true, (73059/500000)⟩, ⟨247, true, (46953/125000)⟩, ⟨347, true, (112379/500000)⟩, ⟨267, true, (112377/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [82, 94, 38, 39, 62, 16, 15], ⟨469, true, (354337/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [81, 12, 105, 53, 13, 79], ⟨456, false, (35993/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [82, 99, 65, 51, 15, 25], ⟨17, true, (3286/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [83, 100, 66, 52, 15, 76], ⟨347, false, (7134/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [83, 45, 107, 108, 65, 22], ⟨356, true, (169891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 102, 104, 106, 30, 120, 18], ⟨37, true, (217291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [83, 48, 104, 105, 66, 27, 26], ⟨78, true, (408787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [84, 49, 105, 106, 112, 64, 60], ⟨378, true, (162679/1000000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (162679/1000000)⟩, ⟨78, true, (408787/1000000)⟩, ⟨37, true, (217291/500000)⟩, ⟨356, true, (169891/1000000)⟩, ⟨347, false, (7134/15625)⟩, ⟨17, true, (3286/15625)⟩, ⟨456, false, (35993/100000)⟩, ⟨469, true, (354337/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨378, true, (162679/1000000)⟩, ⟨78, true, (408787/1000000)⟩, ⟨37, true, (217291/500000)⟩, ⟨356, true, (169891/1000000)⟩, ⟨347, false, (7134/15625)⟩, ⟨17, true, (3286/15625)⟩, ⟨456, false, (35993/100000)⟩, ⟨469, true, (354337/1000000)⟩, ⟨279, false, (203597/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨236, true, (31329/250000)⟩, ⟨679, true, (26077/250000)⟩, ⟨467, true, (73059/500000)⟩, ⟨247, true, (46953/125000)⟩, ⟨347, true, (112379/500000)⟩, ⟨267, true, (112377/1000000)⟩, ⟨678, true, (153707/1000000)⟩, ⟨468, true, (85343/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨156, true, (357601/1000000)⟩, ⟨345, false, (140763/500000)⟩, ⟨13, true, (394723/1000000)⟩, ⟨589, true, (82549/250000)⟩, ⟨489, true, (71681/200000)⟩, ⟨149, true, (288273/1000000)⟩, ⟨139, true, (348063/1000000)⟩, ⟨245, true, (337667/1000000)⟩, ⟨89, true, (593113/1000000)⟩, ⟨59, true, (360793/1000000)⟩, ⟨49, true, (245997/500000)⟩, ⟨24, true, (30817/100000)⟩, ⟨379, true, (135427/1000000)⟩, ⟨578, true, (36049/250000)⟩, ⟨456, true, (151667/1000000)⟩, ⟨56, true, (25913/125000)⟩, ⟨26, true, (12217/100000)⟩, ⟨268, true, (24267/200000)⟩, ⟨269, true, (168901/1000000)⟩, ⟨14, true, (43571/125000)⟩, ⟨248, true, (31941/200000)⟩, ⟨138, true, (301351/1000000)⟩, ⟨135, true, (359237/500000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 34, 35, 38, 40, 44, 45, 46, 53, 56, 59, 65, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 63, 65, 32, 41, 40, 25], ⟨137, true, (369161/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 64, 66, 33, 4, 10, 74], ⟨367, true, (106747/1000000)⟩⟩, ⟨.polynomial 59, [17, 13], ⟨249, true, (144707/200000)⟩⟩, ⟨.polynomial 60, [1, 21], ⟨135, true, (8981/12500)⟩⟩, ⟨.polynomial 62, [88, 85, 21], ⟨48, true, (178343/500000)⟩⟩, ⟨.polynomial 63, [88, 10, 72], ⟨15, true, (24769/62500)⟩⟩, ⟨.polynomial 106, [16, 84, 9], ⟨235, true, (388207/1000000)⟩⟩, ⟨.polynomial 91, [17, 22, 5], ⟨237, true, (8611/25000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (8611/25000)⟩, ⟨235, true, (388207/1000000)⟩, ⟨15, true, (24769/62500)⟩, ⟨48, true, (178343/500000)⟩, ⟨135, true, (8981/12500)⟩, ⟨249, true, (144707/200000)⟩, ⟨367, true, (106747/1000000)⟩, ⟨137, true, (369161/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [18, 45, 81], ⟨239, true, (387217/1000000)⟩⟩, ⟨.polynomial 100, [24, 45, 25], ⟨278, true, (387419/1000000)⟩⟩, ⟨.polynomial 1, [24, 41, 78], ⟨349, true, (90637/200000)⟩⟩, ⟨.polynomial 68, [85, 20, 75], ⟨138, true, (150677/500000)⟩⟩, ⟨.polynomial 92, [30, 77, 23], ⟨569, true, (302191/1000000)⟩⟩, ⟨.polynomial 5, [93, 10, 4, 52, 65], ⟨234, true, (73719/500000)⟩⟩, ⟨.polynomial 107, [101, 10, 35, 7, 75], ⟨123, true, (10179/40000)⟩⟩, ⟨.polynomial 93, [36, 13, 17, 89, 58], ⟨36, true, (29623/200000)⟩⟩]
def state51 : List Endpoint := [⟨36, true, (29623/200000)⟩, ⟨123, true, (10179/40000)⟩, ⟨234, true, (73719/500000)⟩, ⟨569, true, (302191/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨349, true, (90637/200000)⟩, ⟨278, true, (387419/1000000)⟩, ⟨239, true, (387217/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 8, [93, 4, 91, 12, 60], ⟨358, true, (149213/1000000)⟩⟩, ⟨.polynomial 10, [92, 42, 6, 5, 61], ⟨389, true, (29289/125000)⟩⟩, ⟨.polynomial 112, [56, 41, 13, 42, 77], ⟨148, true, (137077/500000)⟩⟩, ⟨.polynomial 94, [5, 89, 45, 94, 39], ⟨248, true, (641/4000)⟩⟩, ⟨.polynomial 73, [105, 92, 14, 97, 71], ⟨45, true, (128633/500000)⟩⟩, ⟨.polynomial 14, [106, 88, 104, 17, 79], ⟨357, true, (38019/200000)⟩⟩, ⟨.polynomial 108, [43, 94, 16, 98, 73], ⟨14, true, (352627/1000000)⟩⟩, ⟨.polynomial 101, [44, 42, 17, 97, 74], ⟨16, true, (41171/200000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (41171/200000)⟩, ⟨14, true, (352627/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨45, true, (128633/500000)⟩, ⟨248, true, (641/4000)⟩, ⟨148, true, (137077/500000)⟩, ⟨389, true, (29289/125000)⟩, ⟨358, true, (149213/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [45, 91, 18, 23, 75], ⟨17, true, (211637/1000000)⟩⟩, ⟨.polynomial 96, [104, 12, 103, 32, 31], ⟨269, true, (42409/250000)⟩⟩, ⟨.polynomial 97, [18, 94, 39, 57, 30], ⟨279, true, (90787/500000)⟩⟩, ⟨.polynomial 102, [40, 90, 17, 95, 35], ⟨478, true, (174273/1000000)⟩⟩, ⟨.polynomial 98, [27, 96, 59, 97, 32], ⟨179, true, (102779/1000000)⟩⟩, ⟨.polynomial 109, [103, 57, 102, 23, 54, 63, 90], ⟨169, true, (82433/500000)⟩⟩, ⟨.polynomial 20, [107, 5, 102, 32, 106, 113, 81], ⟨47, true, (113093/500000)⟩⟩, ⟨.polynomial 75, [27, 66, 25, 41, 52, 109, 92], ⟨126, true, (201391/1000000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (201391/1000000)⟩, ⟨47, true, (113093/500000)⟩, ⟨169, true, (82433/500000)⟩, ⟨179, true, (102779/1000000)⟩, ⟨478, true, (174273/1000000)⟩, ⟨279, true, (90787/500000)⟩, ⟨269, true, (42409/250000)⟩, ⟨17, true, (211637/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 76, [102, 42, 15, 111, 107, 110, 52], ⟨268, true, (12141/100000)⟩⟩, ⟨.polynomial 110, [63, 107, 112, 54, 117, 18, 77], ⟨26, true, (3859/31250)⟩⟩, ⟨.polynomial 77, [13, 108, 67, 55, 118, 30, 78], ⟨56, true, (208891/1000000)⟩⟩, ⟨.polynomial 79, [119, 34, 47, 56, 4, 109, 79], ⟨67, true, (78393/500000)⟩⟩, ⟨.polynomial 80, [120, 61, 43, 57, 65, 110, 80], ⟨69, true, (37793/125000)⟩⟩, ⟨.polynomial 81, [17, 110, 60, 47, 34, 46, 89], ⟨346, true, (32719/200000)⟩⟩, ⟨.polynomial 104, [33, 103, 61, 121, 65, 109, 97], ⟨578, true, (146451/1000000)⟩⟩, ⟨.polynomial 85, [20, 112, 27, 46, 114, 9, 83], ⟨689, true, (204729/1000000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (204729/1000000)⟩, ⟨578, true, (146451/1000000)⟩, ⟨346, true, (32719/200000)⟩, ⟨69, true, (37793/125000)⟩, ⟨67, true, (78393/500000)⟩, ⟨56, true, (208891/1000000)⟩, ⟨26, true, (3859/31250)⟩, ⟨268, true, (12141/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨689, true, (204729/1000000)⟩, ⟨578, true, (146451/1000000)⟩, ⟨346, true, (32719/200000)⟩, ⟨69, true, (37793/125000)⟩, ⟨67, true, (78393/500000)⟩, ⟨56, true, (208891/1000000)⟩, ⟨26, true, (3859/31250)⟩, ⟨268, true, (12141/100000)⟩, ⟨126, true, (201391/1000000)⟩, ⟨47, true, (113093/500000)⟩, ⟨169, true, (82433/500000)⟩, ⟨179, true, (102779/1000000)⟩, ⟨478, true, (174273/1000000)⟩, ⟨279, true, (90787/500000)⟩, ⟨269, true, (42409/250000)⟩, ⟨17, true, (211637/1000000)⟩, ⟨16, true, (41171/200000)⟩, ⟨14, true, (352627/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨248, true, (641/4000)⟩, ⟨389, true, (29289/125000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨36, true, (29623/200000)⟩, ⟨138, true, (150677/500000)⟩, ⟨237, true, (8611/25000)⟩, ⟨15, true, (24769/62500)⟩, ⟨48, true, (178343/500000)⟩, ⟨135, true, (8981/12500)⟩, ⟨249, true, (144707/200000)⟩, ⟨367, true, (106747/1000000)⟩, ⟨137, true, (369161/1000000)⟩, ⟨378, true, (162679/1000000)⟩, ⟨78, true, (408787/1000000)⟩, ⟨37, true, (217291/500000)⟩, ⟨469, true, (354337/1000000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨13, true, (394723/1000000)⟩, ⟨589, true, (82549/250000)⟩, ⟨489, true, (71681/200000)⟩, ⟨245, true, (337667/1000000)⟩, ⟨379, true, (135427/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 47, 49, 58, 61, 62, 63, 66, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [85, 11, 25, 41, 37, 65, 51], ⟨79, true, (44113/250000)⟩⟩, ⟨.polynomial 36, [28, 64, 24, 66, 22, 12, 47], ⟨379, true, (135521/1000000)⟩⟩, ⟨.polynomial 113, [42, 2, 80, 41, 81, 40, 54], ⟨456, true, (38013/250000)⟩⟩, ⟨.polynomial 111, [9, 87, 82], ⟨24, true, (19343/62500)⟩⟩, ⟨.polynomial 86, [26, 88, 6], ⟨34, true, (40471/100000)⟩⟩, ⟨.polynomial 38, [14, 4, 73], ⟨49, true, (247819/500000)⟩⟩, ⟨.polynomial 39, [89, 21, 73], ⟨15, true, (397637/1000000)⟩⟩, ⟨.polynomial 40, [90, 6, 72], ⟨59, true, (90613/250000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (90613/250000)⟩, ⟨15, true, (397637/1000000)⟩, ⟨49, true, (247819/500000)⟩, ⟨34, true, (40471/100000)⟩, ⟨24, true, (19343/62500)⟩, ⟨456, true, (38013/250000)⟩, ⟨379, true, (135521/1000000)⟩, ⟨79, true, (44113/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 105, [24, 89, 72], ⟨18, true, (78371/200000)⟩⟩, ⟨.polynomial 89, [90, 12, 9], ⟨89, true, (600073/1000000)⟩⟩, ⟨.polynomial 42, [89, 88, 7], ⟨245, true, (84513/250000)⟩⟩, ⟨.polynomial 45, [29, 9, 76], ⟨359, true, (52327/125000)⟩⟩, ⟨.polynomial 47, [86, 85, 22], ⟨139, true, (175433/500000)⟩⟩, ⟨.polynomial 99, [82, 81, 24], ⟨149, true, (288779/1000000)⟩⟩, ⟨.polynomial 49, [26, 82, 77], ⟨489, true, (360273/1000000)⟩⟩, ⟨.polynomial 51, [16, 80, 78], ⟨589, true, (332451/1000000)⟩⟩]
def state56 : List Endpoint := [⟨589, true, (332451/1000000)⟩, ⟨489, true, (360273/1000000)⟩, ⟨149, true, (288779/1000000)⟩, ⟨139, true, (175433/500000)⟩, ⟨359, true, (52327/125000)⟩, ⟨245, true, (84513/250000)⟩, ⟨89, true, (600073/1000000)⟩, ⟨18, true, (78371/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 55, [9], ⟨13, true, (397637/1000000)⟩⟩, ⟨.polynomial 57, [44], ⟨345, false, (3519/12500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 20, 102, 40, 11, 45, 90], ⟨156, true, (44791/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [81, 21, 103, 41, 34, 49, 88], ⟨167, true, (7617/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 93, 23, 42, 46, 95, 5], ⟨468, true, (85963/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [81, 94, 24, 43, 53, 52, 84], ⟨678, true, (155091/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 89, 37, 105, 28, 100, 30], ⟨267, true, (7059/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 90, 38, 106, 18, 100, 99], ⟨347, true, (225127/1000000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (225127/1000000)⟩, ⟨267, true, (7059/62500)⟩, ⟨678, true, (155091/1000000)⟩, ⟨468, true, (85963/500000)⟩, ⟨167, true, (7617/50000)⟩, ⟨156, true, (44791/125000)⟩, ⟨345, false, (3519/12500)⟩, ⟨13, true, (397637/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [81, 89, 23, 107, 20, 13, 52], ⟨247, true, (376731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [82, 90, 24, 108, 109, 22, 59], ⟨467, true, (7331/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [82, 90, 107, 42, 25, 37, 89], ⟨679, true, (104577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [69, 5, 108, 31, 114, 51, 107], ⟨236, true, (31357/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [82, 96, 41, 3, 82], ⟨279, false, (406087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [82, 93, 36, 37, 57, 15, 14], ⟨469, true, (355467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [81, 97, 60, 48, 13, 23], ⟨17, true, (212519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [82, 98, 61, 49, 13, 75], ⟨347, false, (2849/6250)⟩⟩]
def state58 : List Endpoint := [⟨347, false, (2849/6250)⟩, ⟨17, true, (212519/1000000)⟩, ⟨469, true, (355467/1000000)⟩, ⟨279, false, (406087/1000000)⟩, ⟨236, true, (31357/250000)⟩, ⟨679, true, (104577/1000000)⟩, ⟨467, true, (7331/50000)⟩, ⟨247, true, (376731/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [75, 12, 61, 106, 15, 65], ⟨36, true, (148673/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [83, 43, 106, 107, 60, 21], ⟨356, true, (84953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 101, 103, 105, 29, 119, 17], ⟨37, true, (4369/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [83, 46, 103, 104, 61, 26, 25], ⟨78, true, (206153/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [84, 47, 104, 105, 111, 59, 56], ⟨378, true, (162819/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 100, 102, 38, 64, 60, 24], ⟨137, true, (92483/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [83, 101, 103, 39, 4, 73, 111], ⟨367, true, (106749/1000000)⟩⟩, ⟨.polynomial 59, [16, 12], ⟨249, true, (724371/1000000)⟩⟩]
def state59 : List Endpoint := [⟨249, true, (724371/1000000)⟩, ⟨367, true, (106749/1000000)⟩, ⟨137, true, (92483/250000)⟩, ⟨378, true, (162819/1000000)⟩, ⟨78, true, (206153/500000)⟩, ⟨37, true, (4369/10000)⟩, ⟨356, true, (84953/500000)⟩, ⟨36, true, (148673/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨249, true, (724371/1000000)⟩, ⟨367, true, (106749/1000000)⟩, ⟨137, true, (92483/250000)⟩, ⟨378, true, (162819/1000000)⟩, ⟨78, true, (206153/500000)⟩, ⟨37, true, (4369/10000)⟩, ⟨356, true, (84953/500000)⟩, ⟨36, true, (148673/1000000)⟩, ⟨347, false, (2849/6250)⟩, ⟨17, true, (212519/1000000)⟩, ⟨469, true, (355467/1000000)⟩, ⟨279, false, (406087/1000000)⟩, ⟨236, true, (31357/250000)⟩, ⟨467, true, (7331/50000)⟩, ⟨247, true, (376731/1000000)⟩, ⟨347, true, (225127/1000000)⟩, ⟨267, true, (7059/62500)⟩, ⟨678, true, (155091/1000000)⟩, ⟨468, true, (85963/500000)⟩, ⟨156, true, (44791/125000)⟩, ⟨345, false, (3519/12500)⟩, ⟨13, true, (397637/1000000)⟩, ⟨589, true, (332451/1000000)⟩, ⟨489, true, (360273/1000000)⟩, ⟨149, true, (288779/1000000)⟩, ⟨139, true, (175433/500000)⟩, ⟨359, true, (52327/125000)⟩, ⟨245, true, (84513/250000)⟩, ⟨89, true, (600073/1000000)⟩, ⟨59, true, (90613/250000)⟩, ⟨49, true, (247819/500000)⟩, ⟨24, true, (19343/62500)⟩, ⟨456, true, (38013/250000)⟩, ⟨379, true, (135521/1000000)⟩, ⟨69, true, (37793/125000)⟩, ⟨56, true, (208891/1000000)⟩, ⟨26, true, (3859/31250)⟩, ⟨268, true, (12141/100000)⟩, ⟨269, true, (42409/250000)⟩, ⟨14, true, (352627/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨248, true, (641/4000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 43, 45, 46, 47, 54, 57, 58, 59, 61, 63, 75, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 60, [1, 45], ⟨135, true, (359241/500000)⟩⟩, ⟨.polynomial 114, [8, 35, 78], ⟨39, true, (544017/1000000)⟩⟩, ⟨.polynomial 62, [90, 87, 20], ⟨48, true, (178963/500000)⟩⟩, ⟨.polynomial 63, [90, 12, 74], ⟨15, true, (398519/1000000)⟩⟩, ⟨.polynomial 106, [16, 86, 10], ⟨235, true, (194167/500000)⟩⟩, ⟨.polynomial 91, [17, 21, 6], ⟨237, true, (345121/1000000)⟩⟩, ⟨.polynomial 66, [18, 44, 83], ⟨239, true, (12127/31250)⟩⟩, ⟨.polynomial 100, [23, 44, 24], ⟨278, true, (77889/200000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (77889/200000)⟩, ⟨239, true, (12127/31250)⟩, ⟨237, true, (345121/1000000)⟩, ⟨235, true, (194167/500000)⟩, ⟨15, true, (398519/1000000)⟩, ⟨48, true, (178963/500000)⟩, ⟨39, true, (544017/1000000)⟩, ⟨135, true, (359241/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 1, [23, 41, 80], ⟨349, true, (28353/62500)⟩⟩, ⟨.polynomial 5, [93, 9, 2, 50, 65], ⟨234, true, (147923/1000000)⟩⟩, ⟨.polynomial 107, [101, 9, 31, 5, 75], ⟨123, true, (127921/500000)⟩⟩, ⟨.polynomial 93, [32, 12, 16, 89, 58], ⟨36, true, (149061/1000000)⟩⟩, ⟨.polynomial 10, [91, 37, 3, 55, 60], ⟨389, true, (234867/1000000)⟩⟩, ⟨.polynomial 112, [52, 36, 10, 37, 76], ⟨148, true, (277347/1000000)⟩⟩, ⟨.polynomial 94, [4, 88, 41, 93, 34], ⟨248, true, (160541/1000000)⟩⟩, ⟨.polynomial 73, [104, 91, 11, 96, 70], ⟨45, true, (257613/1000000)⟩⟩]
def state61 : List Endpoint := [⟨45, true, (257613/1000000)⟩, ⟨248, true, (160541/1000000)⟩, ⟨148, true, (277347/1000000)⟩, ⟨389, true, (234867/1000000)⟩, ⟨36, true, (149061/1000000)⟩, ⟨123, true, (127921/500000)⟩, ⟨234, true, (147923/1000000)⟩, ⟨349, true, (28353/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 108, [37, 92, 12, 96, 71], ⟨14, true, (177413/500000)⟩⟩, ⟨.polynomial 101, [38, 36, 13, 95, 72], ⟨16, true, (207633/1000000)⟩⟩, ⟨.polynomial 74, [39, 89, 14, 20, 73], ⟨17, true, (213251/1000000)⟩⟩, ⟨.polynomial 97, [13, 91, 33, 52, 27], ⟨279, true, (182413/1000000)⟩⟩, ⟨.polynomial 102, [34, 87, 12, 92, 31], ⟨478, true, (35093/200000)⟩⟩, ⟨.polynomial 98, [23, 93, 54, 94, 29], ⟨179, true, (103121/1000000)⟩⟩, ⟨.polynomial 109, [100, 51, 99, 18, 47, 57, 87], ⟨169, true, (83299/500000)⟩⟩, ⟨.polynomial 20, [104, 4, 99, 28, 103, 110, 78], ⟨47, true, (113593/500000)⟩⟩]
def state62 : List Endpoint := [⟨47, true, (113593/500000)⟩, ⟨169, true, (83299/500000)⟩, ⟨179, true, (103121/1000000)⟩, ⟨478, true, (35093/200000)⟩, ⟨279, true, (182413/1000000)⟩, ⟨17, true, (213251/1000000)⟩, ⟨16, true, (207633/1000000)⟩, ⟨14, true, (177413/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [23, 60, 20, 36, 45, 106, 89], ⟨126, true, (50793/250000)⟩⟩, ⟨.polynomial 115, [51, 61, 54, 37, 23, 107, 90], ⟨269, true, (170861/1000000)⟩⟩, ⟨.polynomial 76, [100, 38, 68, 109, 105, 108, 46], ⟨268, true, (2429/20000)⟩⟩, ⟨.polynomial 110, [58, 105, 110, 48, 115, 16, 75], ⟨26, true, (12421/100000)⟩⟩, ⟨.polynomial 77, [12, 106, 60, 49, 116, 27, 76], ⟨56, true, (209761/1000000)⟩⟩, ⟨.polynomial 79, [117, 31, 42, 50, 5, 107, 77], ⟨67, true, (78941/500000)⟩⟩, ⟨.polynomial 80, [118, 55, 40, 51, 60, 108, 78], ⟨69, true, (305231/1000000)⟩⟩, ⟨.polynomial 116, [28, 108, 54, 19, 61, 75, 90], ⟨346, true, (20607/125000)⟩⟩]
def state63 : List Endpoint := [⟨346, true, (20607/125000)⟩, ⟨69, true, (305231/1000000)⟩, ⟨67, true, (78941/500000)⟩, ⟨56, true, (209761/1000000)⟩, ⟨26, true, (12421/100000)⟩, ⟨268, true, (2429/20000)⟩, ⟨269, true, (170861/1000000)⟩, ⟨126, true, (50793/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨346, true, (20607/125000)⟩, ⟨69, true, (305231/1000000)⟩, ⟨67, true, (78941/500000)⟩, ⟨56, true, (209761/1000000)⟩, ⟨26, true, (12421/100000)⟩, ⟨268, true, (2429/20000)⟩, ⟨269, true, (170861/1000000)⟩, ⟨126, true, (50793/250000)⟩, ⟨47, true, (113593/500000)⟩, ⟨169, true, (83299/500000)⟩, ⟨179, true, (103121/1000000)⟩, ⟨478, true, (35093/200000)⟩, ⟨279, true, (182413/1000000)⟩, ⟨17, true, (213251/1000000)⟩, ⟨16, true, (207633/1000000)⟩, ⟨14, true, (177413/500000)⟩, ⟨248, true, (160541/1000000)⟩, ⟨148, true, (277347/1000000)⟩, ⟨389, true, (234867/1000000)⟩, ⟨36, true, (149061/1000000)⟩, ⟨237, true, (345121/1000000)⟩, ⟨15, true, (398519/1000000)⟩, ⟨48, true, (178963/500000)⟩, ⟨135, true, (359241/500000)⟩, ⟨249, true, (724371/1000000)⟩, ⟨367, true, (106749/1000000)⟩, ⟨137, true, (92483/250000)⟩, ⟨378, true, (162819/1000000)⟩, ⟨78, true, (206153/500000)⟩, ⟨37, true, (4369/10000)⟩, ⟨469, true, (355467/1000000)⟩, ⟨13, true, (397637/1000000)⟩, ⟨589, true, (332451/1000000)⟩, ⟨489, true, (360273/1000000)⟩, ⟨245, true, (84513/250000)⟩, ⟨89, true, (600073/1000000)⟩, ⟨379, true, (135521/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨145, false, (50845889397/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 42, 53, 54, 55, 59, 60, 65, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 104, [22, 65, 33, 83, 35, 71, 59], ⟨578, true, (73789/500000)⟩⟩, ⟨.polynomial 85, [18, 74, 40, 31, 76, 10, 45], ⟨689, true, (51459/250000)⟩⟩, ⟨.polynomial 35, [87, 12, 23, 38, 33, 67, 53], ⟨79, true, (35479/200000)⟩⟩, ⟨.polynomial 36, [26, 66, 42, 68, 41, 13, 49], ⟨379, true, (4237/31250)⟩⟩, ⟨.polynomial 113, [38, 2, 82, 37, 83, 36, 56], ⟨456, true, (153007/1000000)⟩⟩, ⟨.polynomial 111, [9, 89, 84], ⟨24, true, (31021/100000)⟩⟩, ⟨.polynomial 86, [25, 90, 6], ⟨34, true, (406917/1000000)⟩⟩, ⟨.polynomial 38, [15, 4, 75], ⟨49, true, (497581/1000000)⟩⟩]
def state64 : List Endpoint := [⟨49, true, (497581/1000000)⟩, ⟨34, true, (406917/1000000)⟩, ⟨24, true, (31021/100000)⟩, ⟨456, true, (153007/1000000)⟩, ⟨379, true, (4237/31250)⟩, ⟨79, true, (35479/200000)⟩, ⟨689, true, (51459/250000)⟩, ⟨578, true, (73789/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [91, 21, 75], ⟨15, true, (399251/1000000)⟩⟩, ⟨.polynomial 40, [92, 6, 74], ⟨59, true, (72679/200000)⟩⟩, ⟨.polynomial 105, [24, 91, 74], ⟨18, true, (393633/1000000)⟩⟩, ⟨.polynomial 89, [92, 12, 9], ⟨89, true, (604067/1000000)⟩⟩, ⟨.polynomial 42, [91, 90, 7], ⟨245, true, (339007/1000000)⟩⟩, ⟨.polynomial 45, [50, 9, 78], ⟨359, true, (418679/1000000)⟩⟩, ⟨.polynomial 47, [88, 87, 23], ⟨139, true, (176299/500000)⟩⟩, ⟨.polynomial 99, [84, 83, 25], ⟨149, true, (289121/1000000)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (289121/1000000)⟩, ⟨139, true, (176299/500000)⟩, ⟨359, true, (418679/1000000)⟩, ⟨245, true, (339007/1000000)⟩, ⟨89, true, (604067/1000000)⟩, ⟨18, true, (393633/1000000)⟩, ⟨59, true, (72679/200000)⟩, ⟨15, true, (399251/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [27, 84, 79], ⟨489, true, (72293/200000)⟩⟩, ⟨.polynomial 51, [16, 82, 80], ⟨589, true, (166789/500000)⟩⟩, ⟨.polynomial 55, [9], ⟨13, true, (399251/1000000)⟩⟩, ⟨.polynomial 57, [42], ⟨345, false, (140759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [82, 20, 104, 39, 11, 43, 92], ⟨156, true, (2871/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 21, 105, 40, 34, 47, 90], ⟨167, true, (152981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 95, 23, 41, 44, 97, 5], ⟨468, true, (86299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 96, 24, 42, 51, 50, 86], ⟨678, true, (77897/500000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (77897/500000)⟩, ⟨468, true, (86299/500000)⟩, ⟨167, true, (152981/1000000)⟩, ⟨156, true, (2871/8000)⟩, ⟨345, false, (140759/500000)⟩, ⟨13, true, (399251/1000000)⟩, ⟨589, true, (166789/500000)⟩, ⟨489, true, (72293/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 91, 37, 107, 28, 102, 31], ⟨267, true, (113303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 92, 38, 108, 18, 102, 101], ⟨347, true, (56361/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [83, 91, 23, 109, 20, 13, 50], ⟨247, true, (15103/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [84, 92, 24, 110, 111, 22, 57], ⟨467, true, (14713/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [84, 92, 109, 42, 25, 38, 91], ⟨679, true, (104737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [71, 5, 110, 31, 116, 49, 109], ⟨236, true, (31379/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [84, 98, 42, 3, 84], ⟨279, false, (405243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [84, 95, 36, 38, 55, 15, 14], ⟨469, true, (35623/100000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (35623/100000)⟩, ⟨279, false, (405243/1000000)⟩, ⟨236, true, (31379/250000)⟩, ⟨679, true, (104737/1000000)⟩, ⟨467, true, (14713/100000)⟩, ⟨247, true, (15103/40000)⟩, ⟨347, true, (56361/250000)⟩, ⟨267, true, (113303/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 99, 58, 69, 13, 23], ⟨17, true, (106869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [84, 100, 59, 70, 13, 77], ⟨347, false, (56931/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [77, 12, 59, 108, 15, 63], ⟨36, true, (14937/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [85, 44, 108, 109, 58, 21], ⟨356, true, (42479/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [85, 103, 105, 107, 29, 121, 17], ⟨37, true, (438327/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [85, 47, 105, 106, 59, 26, 25], ⟨78, true, (103551/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [86, 48, 106, 107, 113, 77, 56], ⟨378, true, (16293/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 102, 104, 38, 62, 78, 24], ⟨137, true, (92599/250000)⟩⟩]
def state68 : List Endpoint := [⟨137, true, (92599/250000)⟩, ⟨378, true, (16293/100000)⟩, ⟨78, true, (103551/250000)⟩, ⟨37, true, (438327/1000000)⟩, ⟨356, true, (42479/250000)⟩, ⟨36, true, (14937/100000)⟩, ⟨347, false, (56931/125000)⟩, ⟨17, true, (106869/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨137, true, (92599/250000)⟩, ⟨378, true, (16293/100000)⟩, ⟨78, true, (103551/250000)⟩, ⟨37, true, (438327/1000000)⟩, ⟨356, true, (42479/250000)⟩, ⟨36, true, (14937/100000)⟩, ⟨347, false, (56931/125000)⟩, ⟨17, true, (106869/500000)⟩, ⟨469, true, (35623/100000)⟩, ⟨279, false, (405243/1000000)⟩, ⟨236, true, (31379/250000)⟩, ⟨679, true, (104737/1000000)⟩, ⟨467, true, (14713/100000)⟩, ⟨247, true, (15103/40000)⟩, ⟨347, true, (56361/250000)⟩, ⟨267, true, (113303/1000000)⟩, ⟨678, true, (77897/500000)⟩, ⟨468, true, (86299/500000)⟩, ⟨156, true, (2871/8000)⟩, ⟨345, false, (140759/500000)⟩, ⟨13, true, (399251/1000000)⟩, ⟨589, true, (166789/500000)⟩, ⟨489, true, (72293/200000)⟩, ⟨149, true, (289121/1000000)⟩, ⟨139, true, (176299/500000)⟩, ⟨359, true, (418679/1000000)⟩, ⟨245, true, (339007/1000000)⟩, ⟨89, true, (604067/1000000)⟩, ⟨59, true, (72679/200000)⟩, ⟨49, true, (497581/1000000)⟩, ⟨24, true, (31021/100000)⟩, ⟨456, true, (153007/1000000)⟩, ⟨379, true, (4237/31250)⟩, ⟨578, true, (73789/500000)⟩, ⟨69, true, (305231/1000000)⟩, ⟨56, true, (209761/1000000)⟩, ⟨26, true, (12421/100000)⟩, ⟨268, true, (2429/20000)⟩, ⟨269, true, (170861/1000000)⟩, ⟨14, true, (177413/500000)⟩, ⟨248, true, (160541/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (49154110603/100000000000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 39, 41, 43, 44, 45, 46, 55, 56, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 66, 68, 33, 4, 44, 76], ⟨367, true, (427/4000)⟩⟩, ⟨.polynomial 59, [16, 12], ⟨249, true, (72489/100000)⟩⟩, ⟨.polynomial 60, [1, 47], ⟨135, true, (718483/1000000)⟩⟩, ⟨.polynomial 114, [8, 37, 79], ⟨39, true, (547601/1000000)⟩⟩, ⟨.polynomial 62, [91, 88, 21], ⟨48, true, (179299/500000)⟩⟩, ⟨.polynomial 63, [91, 12, 75], ⟨15, true, (199869/500000)⟩⟩, ⟨.polynomial 106, [16, 87, 10], ⟨235, true, (24277/62500)⟩⟩, ⟨.polynomial 91, [17, 22, 6], ⟨237, true, (345569/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (345569/1000000)⟩, ⟨235, true, (24277/62500)⟩, ⟨15, true, (199869/500000)⟩, ⟨48, true, (179299/500000)⟩, ⟨39, true, (547601/1000000)⟩, ⟨135, true, (718483/1000000)⟩, ⟨249, true, (72489/100000)⟩, ⟨367, true, (427/4000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 66, [18, 46, 84], ⟨239, true, (389377/1000000)⟩⟩, ⟨.polynomial 100, [24, 46, 25], ⟨278, true, (390547/1000000)⟩⟩, ⟨.polynomial 1, [24, 42, 81], ⟨349, true, (113507/250000)⟩⟩, ⟨.polynomial 5, [94, 9, 2, 51, 66], ⟨234, true, (148347/1000000)⟩⟩, ⟨.polynomial 107, [102, 9, 32, 5, 76], ⟨123, true, (64153/250000)⟩⟩, ⟨.polynomial 93, [33, 12, 16, 90, 60], ⟨36, true, (149609/1000000)⟩⟩, ⟨.polynomial 10, [92, 38, 3, 57, 62], ⟨389, true, (235249/1000000)⟩⟩, ⟨.polynomial 112, [54, 37, 10, 38, 77], ⟨148, true, (279191/1000000)⟩⟩]
def state70 : List Endpoint := [⟨148, true, (279191/1000000)⟩, ⟨389, true, (235249/1000000)⟩, ⟨36, true, (149609/1000000)⟩, ⟨123, true, (64153/250000)⟩, ⟨234, true, (148347/1000000)⟩, ⟨349, true, (113507/250000)⟩, ⟨278, true, (390547/1000000)⟩, ⟨239, true, (389377/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 94, [4, 89, 42, 94, 35], ⟨248, true, (80499/500000)⟩⟩, ⟨.polynomial 73, [105, 92, 11, 97, 71], ⟨45, true, (64451/250000)⟩⟩, ⟨.polynomial 108, [38, 93, 12, 97, 72], ⟨14, true, (8901/25000)⟩⟩, ⟨.polynomial 101, [39, 37, 13, 96, 73], ⟨16, true, (41737/200000)⟩⟩, ⟨.polynomial 74, [40, 90, 14, 20, 74], ⟨17, true, (214161/1000000)⟩⟩, ⟨.polynomial 97, [13, 92, 34, 53, 27], ⟨279, true, (36593/200000)⟩⟩, ⟨.polynomial 102, [35, 88, 12, 93, 31], ⟨478, true, (176277/1000000)⟩⟩, ⟨.polynomial 98, [23, 94, 55, 95, 29], ⟨179, true, (51659/500000)⟩⟩]
def state71 : List Endpoint := [⟨179, true, (51659/500000)⟩, ⟨478, true, (176277/1000000)⟩, ⟨279, true, (36593/200000)⟩, ⟨17, true, (214161/1000000)⟩, ⟨16, true, (41737/200000)⟩, ⟨14, true, (8901/25000)⟩, ⟨45, true, (64451/250000)⟩, ⟨248, true, (80499/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 109, [101, 52, 100, 18, 48, 59, 88], ⟨169, true, (41901/250000)⟩⟩, ⟨.polynomial 20, [105, 4, 100, 28, 104, 111, 79], ⟨47, true, (227789/1000000)⟩⟩, ⟨.polynomial 75, [23, 62, 20, 36, 46, 107, 90], ⟨126, true, (204163/1000000)⟩⟩, ⟨.polynomial 115, [52, 63, 55, 37, 23, 108, 91], ⟨269, true, (171779/1000000)⟩⟩, ⟨.polynomial 76, [101, 38, 70, 110, 106, 109, 47], ⟨268, true, (121479/1000000)⟩⟩, ⟨.polynomial 110, [59, 106, 111, 49, 116, 16, 77], ⟨26, true, (124611/1000000)⟩⟩, ⟨.polynomial 77, [12, 107, 61, 50, 117, 27, 78], ⟨56, true, (42131/200000)⟩⟩, ⟨.polynomial 79, [118, 31, 43, 51, 5, 108, 79], ⟨67, true, (158631/1000000)⟩⟩]
def state72 : List Endpoint := [⟨67, true, (158631/1000000)⟩, ⟨56, true, (42131/200000)⟩, ⟨26, true, (124611/1000000)⟩, ⟨268, true, (121479/1000000)⟩, ⟨269, true, (171779/1000000)⟩, ⟨126, true, (204163/1000000)⟩, ⟨47, true, (227789/1000000)⟩, ⟨169, true, (41901/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨67, true, (158631/1000000)⟩, ⟨56, true, (42131/200000)⟩, ⟨26, true, (124611/1000000)⟩, ⟨268, true, (121479/1000000)⟩, ⟨269, true, (171779/1000000)⟩, ⟨126, true, (204163/1000000)⟩, ⟨47, true, (227789/1000000)⟩, ⟨169, true, (41901/250000)⟩, ⟨179, true, (51659/500000)⟩, ⟨478, true, (176277/1000000)⟩, ⟨279, true, (36593/200000)⟩, ⟨17, true, (214161/1000000)⟩, ⟨16, true, (41737/200000)⟩, ⟨14, true, (8901/25000)⟩, ⟨248, true, (80499/500000)⟩, ⟨148, true, (279191/1000000)⟩, ⟨389, true, (235249/1000000)⟩, ⟨36, true, (149609/1000000)⟩, ⟨237, true, (345569/1000000)⟩, ⟨15, true, (199869/500000)⟩, ⟨48, true, (179299/500000)⟩, ⟨135, true, (718483/1000000)⟩, ⟨249, true, (72489/100000)⟩, ⟨367, true, (427/4000)⟩, ⟨137, true, (92599/250000)⟩, ⟨378, true, (16293/100000)⟩, ⟨78, true, (103551/250000)⟩, ⟨37, true, (438327/1000000)⟩, ⟨469, true, (35623/100000)⟩, ⟨13, true, (399251/1000000)⟩, ⟨589, true, (166789/500000)⟩, ⟨489, true, (72293/200000)⟩, ⟨139, true, (176299/500000)⟩, ⟨245, true, (339007/1000000)⟩, ⟨89, true, (604067/1000000)⟩, ⟨49, true, (497581/1000000)⟩, ⟨379, true, (4237/31250)⟩, ⟨357, true, (38019/200000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 40, 52, 53, 54, 56, 58, 59, 61, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 80, [82, 32, 28, 29, 35, 73, 44], ⟨69, true, (306923/1000000)⟩⟩, ⟨.polynomial 116, [21, 73, 32, 18, 36, 41, 55], ⟨346, true, (82807/500000)⟩⟩, ⟨.polynomial 103, [31, 30, 34, 84, 82, 0, 61], ⟨146, true, (117213/500000)⟩⟩, ⟨.polynomial 104, [23, 67, 34, 84, 37, 73, 61], ⟨578, true, (74117/500000)⟩⟩, ⟨.polynomial 85, [19, 76, 43, 32, 78, 11, 48], ⟨689, true, (206523/1000000)⟩⟩, ⟨.polynomial 35, [88, 13, 24, 41, 34, 69, 55], ⟨79, true, (177927/1000000)⟩⟩, ⟨.polynomial 36, [27, 68, 45, 70, 44, 14, 52], ⟨379, true, (6781/50000)⟩⟩, ⟨.polynomial 113, [40, 2, 83, 38, 84, 37, 58], ⟨456, true, (153743/1000000)⟩⟩]
def state73 : List Endpoint := [⟨456, true, (153743/1000000)⟩, ⟨379, true, (6781/50000)⟩, ⟨79, true, (177927/1000000)⟩, ⟨689, true, (206523/1000000)⟩, ⟨578, true, (74117/500000)⟩, ⟨146, true, (117213/500000)⟩, ⟨346, true, (82807/500000)⟩, ⟨69, true, (306923/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 111, [10, 90, 85], ⟨24, true, (310611/1000000)⟩⟩, ⟨.polynomial 86, [26, 91, 7], ⟨34, true, (408223/1000000)⟩⟩, ⟨.polynomial 38, [16, 4, 77], ⟨49, true, (124679/250000)⟩⟩, ⟨.polynomial 39, [92, 22, 77], ⟨15, true, (400161/1000000)⟩⟩, ⟨.polynomial 40, [93, 6, 76], ⟨59, true, (363927/1000000)⟩⟩, ⟨.polynomial 105, [25, 92, 76], ⟨18, true, (78937/200000)⟩⟩, ⟨.polynomial 89, [93, 13, 9], ⟨89, true, (303223/500000)⟩⟩, ⟨.polynomial 42, [92, 91, 7], ⟨245, true, (339743/1000000)⟩⟩]
def state74 : List Endpoint := [⟨245, true, (339743/1000000)⟩, ⟨89, true, (303223/500000)⟩, ⟨18, true, (78937/200000)⟩, ⟨59, true, (363927/1000000)⟩, ⟨15, true, (400161/1000000)⟩, ⟨49, true, (124679/250000)⟩, ⟨34, true, (408223/1000000)⟩, ⟨24, true, (310611/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 117, [14, 89, 13], ⟨134, true, (6163/12500)⟩⟩, ⟨.polynomial 45, [54, 10, 81], ⟨359, true, (83743/200000)⟩⟩, ⟨.polynomial 47, [91, 90, 25], ⟨139, true, (88401/250000)⟩⟩, ⟨.polynomial 99, [87, 86, 27], ⟨149, true, (144659/500000)⟩⟩, ⟨.polynomial 49, [29, 87, 82], ⟨489, true, (362277/1000000)⟩⟩, ⟨.polynomial 51, [17, 85, 83], ⟨589, true, (167117/500000)⟩⟩, ⟨.polynomial 55, [10], ⟨13, true, (400161/1000000)⟩⟩, ⟨.polynomial 56, [6], ⟨145, false, (6337/12500)⟩⟩]
def state75 : List Endpoint := [⟨145, false, (6337/12500)⟩, ⟨13, true, (400161/1000000)⟩, ⟨589, true, (167117/500000)⟩, ⟨489, true, (362277/1000000)⟩, ⟨149, true, (144659/500000)⟩, ⟨139, true, (88401/250000)⟩, ⟨359, true, (83743/200000)⟩, ⟨134, true, (6163/12500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 57, [45], ⟨345, false, (281517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [86, 23, 107, 42, 13, 46, 96], ⟨156, true, (359193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [87, 24, 108, 43, 37, 50, 94], ⟨167, true, (38339/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 99, 26, 44, 47, 101, 6], ⟨468, true, (34601/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 100, 27, 45, 54, 53, 90], ⟨678, true, (78099/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [86, 95, 40, 110, 31, 105, 34], ⟨267, true, (113503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [86, 94, 24, 111, 21, 14, 52], ⟨247, true, (378109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [87, 95, 25, 112, 113, 23, 59], ⟨467, true, (147491/1000000)⟩⟩]
def state76 : List Endpoint := [⟨467, true, (147491/1000000)⟩, ⟨247, true, (378109/1000000)⟩, ⟨267, true, (113503/1000000)⟩, ⟨678, true, (78099/500000)⟩, ⟨468, true, (34601/200000)⟩, ⟨167, true, (38339/250000)⟩, ⟨156, true, (359193/1000000)⟩, ⟨345, false, (281517/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [87, 95, 111, 44, 26, 40, 94], ⟨679, true, (104827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [75, 4, 112, 33, 118, 51, 111], ⟨236, true, (62787/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [87, 101, 44, 3, 87], ⟨279, false, (404709/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [87, 98, 38, 40, 57, 15, 14], ⟨469, true, (356703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [86, 102, 60, 73, 13, 24], ⟨17, true, (5361/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [87, 103, 61, 74, 12, 81], ⟨347, false, (455211/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [81, 11, 61, 111, 15, 65], ⟨36, true, (149783/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [88, 46, 111, 112, 60, 21], ⟨356, true, (169921/1000000)⟩⟩]
def state77 : List Endpoint := [⟨356, true, (169921/1000000)⟩, ⟨36, true, (149783/1000000)⟩, ⟨347, false, (455211/1000000)⟩, ⟨17, true, (5361/25000)⟩, ⟨469, true, (356703/1000000)⟩, ⟨279, false, (404709/1000000)⟩, ⟨236, true, (62787/500000)⟩, ⟨679, true, (104827/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨356, true, (169921/1000000)⟩, ⟨36, true, (149783/1000000)⟩, ⟨347, false, (455211/1000000)⟩, ⟨17, true, (5361/25000)⟩, ⟨469, true, (356703/1000000)⟩, ⟨279, false, (404709/1000000)⟩, ⟨236, true, (62787/500000)⟩, ⟨679, true, (104827/1000000)⟩, ⟨467, true, (147491/1000000)⟩, ⟨247, true, (378109/1000000)⟩, ⟨267, true, (113503/1000000)⟩, ⟨678, true, (78099/500000)⟩, ⟨468, true, (34601/200000)⟩, ⟨156, true, (359193/1000000)⟩, ⟨345, false, (281517/1000000)⟩, ⟨145, false, (6337/12500)⟩, ⟨13, true, (400161/1000000)⟩, ⟨589, true, (167117/500000)⟩, ⟨489, true, (362277/1000000)⟩, ⟨149, true, (144659/500000)⟩, ⟨139, true, (88401/250000)⟩, ⟨359, true, (83743/200000)⟩, ⟨134, true, (6163/12500)⟩, ⟨245, true, (339743/1000000)⟩, ⟨89, true, (303223/500000)⟩, ⟨18, true, (78937/200000)⟩, ⟨59, true, (363927/1000000)⟩, ⟨49, true, (124679/250000)⟩, ⟨34, true, (408223/1000000)⟩, ⟨24, true, (310611/1000000)⟩, ⟨379, true, (6781/50000)⟩, ⟨578, true, (74117/500000)⟩, ⟨69, true, (306923/1000000)⟩, ⟨56, true, (42131/200000)⟩, ⟨26, true, (124611/1000000)⟩, ⟨268, true, (121479/1000000)⟩, ⟨269, true, (171779/1000000)⟩, ⟨179, true, (51659/500000)⟩, ⟨14, true, (8901/25000)⟩, ⟨248, true, (80499/500000)⟩, ⟨389, true, (235249/1000000)⟩, ⟨48, true, (179299/500000)⟩, ⟨135, true, (718483/1000000)⟩, ⟨357, true, (38019/200000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨149, false, (93151333119/200000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (13527/100000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 36, 39, 41, 42, 43, 44, 48, 53, 54, 56, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 72, 74, 76, 28, 89, 16], ⟨37, true, (219629/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 38, 74, 75, 42, 26, 25], ⟨78, true, (103823/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [56, 39, 75, 76, 82, 47, 42], ⟨378, true, (81503/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [54, 71, 73, 34, 45, 48, 23], ⟨137, true, (370669/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 72, 74, 35, 4, 50, 82], ⟨367, true, (106751/1000000)⟩⟩, ⟨.polynomial 59, [15, 12], ⟨249, true, (36259/50000)⟩⟩, ⟨.polynomial 60, [1, 53], ⟨135, true, (179621/250000)⟩⟩, ⟨.polynomial 114, [8, 39, 85], ⟨39, true, (274853/500000)⟩⟩]
def state78 : List Endpoint := [⟨39, true, (274853/500000)⟩, ⟨135, true, (179621/250000)⟩, ⟨249, true, (36259/50000)⟩, ⟨367, true, (106751/1000000)⟩, ⟨137, true, (370669/1000000)⟩, ⟨378, true, (81503/500000)⟩, ⟨78, true, (103823/250000)⟩, ⟨37, true, (219629/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 62, [96, 93, 20], ⟨48, true, (71801/200000)⟩⟩, ⟨.polynomial 63, [96, 12, 81], ⟨15, true, (10011/25000)⟩⟩, ⟨.polynomial 106, [16, 92, 10], ⟨235, true, (77699/200000)⟩⟩, ⟨.polynomial 91, [17, 21, 6], ⟨237, true, (86457/250000)⟩⟩, ⟨.polynomial 66, [18, 48, 90], ⟨239, true, (390353/1000000)⟩⟩, ⟨.polynomial 100, [23, 48, 24], ⟨278, true, (19559/50000)⟩⟩, ⟨.polynomial 5, [98, 8, 1, 53, 71], ⟨234, true, (148761/1000000)⟩⟩, ⟨.polynomial 107, [106, 8, 31, 4, 81], ⟨123, true, (5141/20000)⟩⟩]
def state79 : List Endpoint := [⟨123, true, (5141/20000)⟩, ⟨234, true, (148761/1000000)⟩, ⟨278, true, (19559/50000)⟩, ⟨239, true, (390353/1000000)⟩, ⟨237, true, (86457/250000)⟩, ⟨235, true, (77699/200000)⟩, ⟨15, true, (10011/25000)⟩, ⟨48, true, (71801/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 93, [32, 11, 15, 95, 65], ⟨36, true, (149939/1000000)⟩⟩, ⟨.polynomial 112, [55, 35, 8, 36, 81], ⟨148, true, (140147/500000)⟩⟩, ⟨.polynomial 94, [3, 93, 41, 98, 32], ⟨248, true, (80689/500000)⟩⟩, ⟨.polynomial 101, [35, 32, 9, 98, 75], ⟨16, true, (104643/500000)⟩⟩, ⟨.polynomial 74, [36, 92, 10, 16, 76], ⟨17, true, (107343/500000)⟩⟩, ⟨.polynomial 97, [9, 94, 30, 51, 23], ⟨279, true, (91651/500000)⟩⟩, ⟨.polynomial 102, [31, 90, 8, 95, 27], ⟨478, true, (88389/500000)⟩⟩, ⟨.polynomial 98, [19, 96, 53, 97, 25], ⟨179, true, (20687/200000)⟩⟩]
def state80 : List Endpoint := [⟨179, true, (20687/200000)⟩, ⟨478, true, (88389/500000)⟩, ⟨279, true, (91651/500000)⟩, ⟨17, true, (107343/500000)⟩, ⟨16, true, (104643/500000)⟩, ⟨248, true, (80689/500000)⟩, ⟨148, true, (140147/500000)⟩, ⟨36, true, (149939/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 109, [103, 50, 102, 14, 44, 57, 90], ⟨169, true, (84173/500000)⟩⟩, ⟨.polynomial 20, [106, 4, 102, 24, 47, 112, 81], ⟨47, true, (57083/250000)⟩⟩, ⟨.polynomial 75, [19, 60, 16, 32, 42, 108, 92], ⟨126, true, (204723/1000000)⟩⟩, ⟨.polynomial 115, [48, 61, 53, 33, 19, 109, 93], ⟨269, true, (86153/500000)⟩⟩, ⟨.polynomial 76, [103, 34, 72, 111, 108, 110, 42], ⟨268, true, (121499/1000000)⟩⟩, ⟨.polynomial 110, [58, 108, 112, 45, 117, 13, 79], ⟨26, true, (31209/250000)⟩⟩, ⟨.polynomial 79, [118, 26, 38, 46, 4, 109, 80], ⟨67, true, (79561/500000)⟩⟩, ⟨.polynomial 80, [119, 51, 35, 47, 58, 110, 81], ⟨69, true, (307911/1000000)⟩⟩]
def state81 : List Endpoint := [⟨69, true, (307911/1000000)⟩, ⟨67, true, (79561/500000)⟩, ⟨26, true, (31209/250000)⟩, ⟨268, true, (121499/1000000)⟩, ⟨269, true, (86153/500000)⟩, ⟨126, true, (204723/1000000)⟩, ⟨47, true, (57083/250000)⟩, ⟨169, true, (84173/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨69, true, (307911/1000000)⟩, ⟨67, true, (79561/500000)⟩, ⟨26, true, (31209/250000)⟩, ⟨268, true, (121499/1000000)⟩, ⟨269, true, (86153/500000)⟩, ⟨126, true, (204723/1000000)⟩, ⟨47, true, (57083/250000)⟩, ⟨169, true, (84173/500000)⟩, ⟨179, true, (20687/200000)⟩, ⟨478, true, (88389/500000)⟩, ⟨279, true, (91651/500000)⟩, ⟨17, true, (107343/500000)⟩, ⟨16, true, (104643/500000)⟩, ⟨248, true, (80689/500000)⟩, ⟨148, true, (140147/500000)⟩, ⟨36, true, (149939/1000000)⟩, ⟨237, true, (86457/250000)⟩, ⟨15, true, (10011/25000)⟩, ⟨48, true, (71801/200000)⟩, ⟨135, true, (179621/250000)⟩, ⟨249, true, (36259/50000)⟩, ⟨367, true, (106751/1000000)⟩, ⟨137, true, (370669/1000000)⟩, ⟨378, true, (81503/500000)⟩, ⟨78, true, (103823/250000)⟩, ⟨37, true, (219629/500000)⟩, ⟨469, true, (356703/1000000)⟩, ⟨13, true, (400161/1000000)⟩, ⟨589, true, (167117/500000)⟩, ⟨489, true, (362277/1000000)⟩, ⟨139, true, (88401/250000)⟩, ⟨245, true, (339743/1000000)⟩, ⟨89, true, (303223/500000)⟩, ⟨49, true, (124679/250000)⟩, ⟨379, true, (6781/50000)⟩, ⟨357, true, (38019/200000)⟩, ⟨358, true, (149213/1000000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨78, false, (360541/500000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨158, false, (5081327977/6250000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨249, false, (437909/500000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨18, false, (374449/500000)⟩, ⟨59, false, (161898048349/250000000000)⟩, ⟨15, false, (32379728377/50000000000)⟩, ⟨49, false, (83074072051/100000000000)⟩, ⟨39, false, (6498216611/8000000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨34, false, (3039524141/4000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 36, 48, 49, 50, 52, 55, 56, 59, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 116, [18, 69, 29, 15, 33, 38, 51], ⟨346, true, (166083/1000000)⟩⟩, ⟨.polynomial 103, [28, 27, 31, 79, 77, 0, 57], ⟨146, true, (235227/1000000)⟩⟩, ⟨.polynomial 104, [20, 63, 31, 79, 34, 69, 57], ⟨578, true, (37159/250000)⟩⟩, ⟨.polynomial 85, [17, 72, 40, 29, 74, 10, 45], ⟨689, true, (103479/500000)⟩⟩, ⟨.polynomial 35, [83, 12, 21, 38, 31, 65, 51], ⟨79, true, (89117/500000)⟩⟩, ⟨.polynomial 36, [24, 64, 42, 66, 41, 13, 49], ⟨379, true, (67821/500000)⟩⟩, ⟨.polynomial 113, [37, 2, 78, 35, 79, 34, 54], ⟨456, true, (77121/500000)⟩⟩, ⟨.polynomial 111, [9, 85, 80], ⟨24, true, (77709/250000)⟩⟩]
def state82 : List Endpoint := [⟨24, true, (77709/250000)⟩, ⟨456, true, (77121/500000)⟩, ⟨379, true, (67821/500000)⟩, ⟨79, true, (89117/500000)⟩, ⟨689, true, (103479/500000)⟩, ⟨578, true, (37159/250000)⟩, ⟨146, true, (235227/1000000)⟩, ⟨346, true, (166083/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 86, [23, 86, 7], ⟨34, true, (204511/500000)⟩⟩, ⟨.polynomial 38, [15, 4, 73], ⟨49, true, (249783/500000)⟩⟩, ⟨.polynomial 39, [87, 21, 73], ⟨15, true, (200343/500000)⟩⟩, ⟨.polynomial 40, [88, 6, 72], ⟨59, true, (182117/500000)⟩⟩, ⟨.polynomial 42, [85, 84, 5], ⟨245, true, (170121/500000)⟩⟩, ⟨.polynomial 117, [12, 83, 11], ⟨134, true, (49431/100000)⟩⟩, ⟨.polynomial 45, [49, 8, 75], ⟨359, true, (418737/1000000)⟩⟩, ⟨.polynomial 47, [85, 84, 22], ⟨139, true, (177173/500000)⟩⟩]
def state83 : List Endpoint := [⟨139, true, (177173/500000)⟩, ⟨359, true, (418737/1000000)⟩, ⟨134, true, (49431/100000)⟩, ⟨245, true, (170121/500000)⟩, ⟨59, true, (182117/500000)⟩, ⟨15, true, (200343/500000)⟩, ⟨49, true, (249783/500000)⟩, ⟨34, true, (204511/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 99, [81, 80, 24], ⟨149, true, (57887/200000)⟩⟩, ⟨.polynomial 49, [26, 81, 76], ⟨489, true, (181389/500000)⟩⟩, ⟨.polynomial 55, [7], ⟨13, true, (200343/500000)⟩⟩, ⟨.polynomial 56, [5], ⟨145, false, (50569/100000)⟩⟩, ⟨.polynomial 57, [39], ⟨345, false, (70379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [79, 20, 99, 36, 32, 43, 86], ⟨167, true, (153579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [78, 91, 22, 37, 40, 93, 4], ⟨468, true, (86627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [79, 92, 23, 38, 47, 46, 82], ⟨678, true, (156437/1000000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (156437/1000000)⟩, ⟨468, true, (86627/500000)⟩, ⟨167, true, (153579/1000000)⟩, ⟨345, false, (70379/250000)⟩, ⟨145, false, (50569/100000)⟩, ⟨13, true, (200343/500000)⟩, ⟨489, true, (181389/500000)⟩, ⟨149, true, (57887/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 87, 35, 101, 26, 96, 29], ⟨267, true, (7101/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [78, 86, 20, 102, 17, 12, 45], ⟨247, true, (5913/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [78, 86, 101, 38, 21, 34, 85], ⟨679, true, (1311/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [67, 3, 102, 28, 108, 43, 101], ⟨236, true, (125607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 92, 38, 2, 78], ⟨279, false, (202193/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 89, 32, 34, 49, 12, 11], ⟨469, true, (71397/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [77, 93, 52, 65, 11, 19], ⟨17, true, (3357/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [78, 94, 53, 66, 10, 73], ⟨347, false, (14221/31250)⟩⟩]
def state85 : List Endpoint := [⟨347, false, (14221/31250)⟩, ⟨17, true, (3357/15625)⟩, ⟨469, true, (71397/200000)⟩, ⟨279, false, (202193/500000)⟩, ⟨236, true, (125607/1000000)⟩, ⟨679, true, (1311/12500)⟩, ⟨247, true, (5913/15625)⟩, ⟨267, true, (7101/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨347, false, (14221/31250)⟩, ⟨17, true, (3357/15625)⟩, ⟨469, true, (71397/200000)⟩, ⟨279, false, (202193/500000)⟩, ⟨236, true, (125607/1000000)⟩, ⟨679, true, (1311/12500)⟩, ⟨247, true, (5913/15625)⟩, ⟨267, true, (7101/62500)⟩, ⟨678, true, (156437/1000000)⟩, ⟨468, true, (86627/500000)⟩, ⟨167, true, (153579/1000000)⟩, ⟨345, false, (70379/250000)⟩, ⟨145, false, (50569/100000)⟩, ⟨13, true, (200343/500000)⟩, ⟨489, true, (181389/500000)⟩, ⟨139, true, (177173/500000)⟩, ⟨359, true, (418737/1000000)⟩, ⟨245, true, (170121/500000)⟩, ⟨59, true, (182117/500000)⟩, ⟨49, true, (249783/500000)⟩, ⟨34, true, (204511/500000)⟩, ⟨379, true, (67821/500000)⟩, ⟨578, true, (37159/250000)⟩, ⟨346, true, (166083/1000000)⟩, ⟨69, true, (307911/1000000)⟩, ⟨26, true, (31209/250000)⟩, ⟨268, true, (121499/1000000)⟩, ⟨269, true, (86153/500000)⟩, ⟨169, true, (84173/500000)⟩, ⟨478, true, (88389/500000)⟩, ⟨248, true, (80689/500000)⟩, ⟨135, true, (179621/250000)⟩, ⟨367, true, (106751/1000000)⟩, ⟨37, true, (219629/500000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨567, true, (104883/1000000)⟩, ⟨137, false, (557347/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (335700465413/500000000000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨139, false, (4979210899/8000000000)⟩, ⟨135, false, (86473/100000)⟩, ⟨289, false, (437909/500000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨35, false, (86473/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (605227/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 26, 29, 31, 32, 34, 35, 36, 39, 41, 45, 51, 53, 57, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 83, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [37, 10, 32, 58, 13, 33], ⟨36, true, (3751/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 29, 58, 59, 32, 17], ⟨356, true, (6797/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 53, 55, 57, 22, 69, 15], ⟨37, true, (87967/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 50, 55, 32, 26, 38, 60], ⟨367, true, (13349/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 51, 53, 26, 35, 38, 19], ⟨137, true, (23179/62500)⟩⟩, ⟨.polynomial 59, [12, 10], ⟨249, true, (362673/500000)⟩⟩, ⟨.polynomial 60, [2, 42], ⟨135, true, (28741/40000)⟩⟩, ⟨.polynomial 114, [6, 31, 64], ⟨39, true, (550951/1000000)⟩⟩]
def state86 : List Endpoint := [⟨39, true, (550951/1000000)⟩, ⟨135, true, (28741/40000)⟩, ⟨249, true, (362673/500000)⟩, ⟨137, true, (23179/62500)⟩, ⟨367, true, (13349/125000)⟩, ⟨37, true, (87967/200000)⟩, ⟨356, true, (6797/40000)⟩, ⟨36, true, (3751/25000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 62, [74, 71, 17], ⟨48, true, (179627/500000)⟩⟩, ⟨.polynomial 63, [74, 10, 60], ⟨15, true, (25053/62500)⟩⟩, ⟨.polynomial 106, [14, 70, 8], ⟨235, true, (97133/250000)⟩⟩, ⟨.polynomial 91, [15, 18, 7], ⟨237, true, (69203/200000)⟩⟩, ⟨.polynomial 66, [16, 39, 69], ⟨239, true, (390913/1000000)⟩⟩, ⟨.polynomial 100, [20, 39, 21], ⟨278, true, (6118/15625)⟩⟩, ⟨.polynomial 5, [76, 8, 1, 44, 57], ⟨234, true, (149051/1000000)⟩⟩, ⟨.polynomial 107, [84, 8, 28, 4, 61], ⟨123, true, (64327/250000)⟩⟩]
def state87 : List Endpoint := [⟨123, true, (64327/250000)⟩, ⟨234, true, (149051/1000000)⟩, ⟨278, true, (6118/15625)⟩, ⟨239, true, (390913/1000000)⟩, ⟨237, true, (69203/200000)⟩, ⟨235, true, (97133/250000)⟩, ⟨15, true, (25053/62500)⟩, ⟨48, true, (179627/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 93, [29, 12, 13, 74, 53], ⟨36, true, (75083/500000)⟩⟩, ⟨.polynomial 94, [2, 71, 34, 76, 28], ⟨248, true, (4041/25000)⟩⟩, ⟨.polynomial 74, [31, 69, 8, 13, 60], ⟨17, true, (6719/31250)⟩⟩, ⟨.polynomial 97, [7, 71, 25, 40, 19], ⟨279, true, (18351/100000)⟩⟩, ⟨.polynomial 102, [26, 67, 6, 72, 23], ⟨478, true, (177079/1000000)⟩⟩, ⟨.polynomial 98, [16, 73, 42, 74, 21], ⟨179, true, (103511/1000000)⟩⟩, ⟨.polynomial 75, [15, 47, 12, 26, 35, 82, 68], ⟨126, true, (205047/1000000)⟩⟩, ⟨.polynomial 115, [39, 48, 41, 27, 15, 83, 69], ⟨269, true, (172611/1000000)⟩⟩]
def state88 : List Endpoint := [⟨269, true, (172611/1000000)⟩, ⟨126, true, (205047/1000000)⟩, ⟨179, true, (103511/1000000)⟩, ⟨478, true, (177079/1000000)⟩, ⟨279, true, (18351/100000)⟩, ⟨17, true, (6719/31250)⟩, ⟨248, true, (4041/25000)⟩, ⟨36, true, (75083/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨269, true, (172611/1000000)⟩, ⟨126, true, (205047/1000000)⟩, ⟨179, true, (103511/1000000)⟩, ⟨478, true, (177079/1000000)⟩, ⟨279, true, (18351/100000)⟩, ⟨17, true, (6719/31250)⟩, ⟨248, true, (4041/25000)⟩, ⟨36, true, (75083/500000)⟩, ⟨123, true, (64327/250000)⟩, ⟨237, true, (69203/200000)⟩, ⟨48, true, (179627/500000)⟩, ⟨135, true, (28741/40000)⟩, ⟨249, true, (362673/500000)⟩, ⟨469, true, (71397/200000)⟩, ⟨236, true, (125607/1000000)⟩, ⟨468, true, (86627/500000)⟩, ⟨13, true, (200343/500000)⟩, ⟨489, true, (181389/500000)⟩, ⟨139, true, (177173/500000)⟩, ⟨49, true, (249783/500000)⟩, ⟨138, true, (150677/500000)⟩, ⟨368, true, (57677/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (64352765953/100000000000)⟩, ⟨128, false, (411094466581/500000000000)⟩, ⟨89, false, (874477/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 17, 18, 26, 28, 33, 37, 38, 39, 43, 58, 59, 62, 64, 68, 69, 71, 72, 74, 75, 76, 77, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 80, [41, 18, 13, 16, 19, 34, 22], ⟨69, true, (308533/1000000)⟩⟩, ⟨.polynomial 118, [37, 21, 16, 9, 7, 35, 23], ⟨268, true, (2431/20000)⟩⟩, ⟨.polynomial 116, [12, 35, 19, 9, 21, 23, 27], ⟨346, true, (166401/1000000)⟩⟩, ⟨.polynomial 39, [43, 8, 32], ⟨15, true, (25063/62500)⟩⟩, ⟨.polynomial 119, [18, 4, 37], ⟨239, true, (195609/500000)⟩⟩, ⟨.polynomial 99, [36, 35, 7], ⟨149, true, (289511/1000000)⟩⟩, ⟨.polynomial 49, [9, 36, 32], ⟨489, true, (363079/1000000)⟩⟩, ⟨.polynomial 55, [3], ⟨13, true, (25063/62500)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (25063/62500)⟩, ⟨489, true, (363079/1000000)⟩, ⟨149, true, (289511/1000000)⟩, ⟨239, true, (195609/500000)⟩, ⟨15, true, (25063/62500)⟩, ⟨346, true, (166401/1000000)⟩, ⟨268, true, (2431/20000)⟩, ⟨69, true, (308533/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [32, 35, 6, 9, 20, 2, 1], ⟨469, true, (89289/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [32, 35, 39, 12, 6, 30, 42], ⟨367, true, (53419/500000)⟩⟩]
def state90 : List Endpoint := [⟨367, true, (53419/500000)⟩, ⟨469, true, (89289/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-25063/62500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-179627/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-195609/500000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-362673/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-28741/40000),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-363079/1000000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-289511/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-69203/200000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-53419/500000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-18351/100000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-308533/1000000),[])]
def factor23 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-89289/250000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (25063/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((25063/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (179627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((179627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (195609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((195609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (362673/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((362673/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (28741/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((28741/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (363079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((363079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (289511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((289511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (69203/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((69203/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (53419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((53419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (18351/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((18351/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (308533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((308533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (89289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((89289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(229137/500000)), ((15477/25000),(431103/500000)), ((242609/500000),(400471/500000)), ((15477/25000),(431103/500000)), ((295539/500000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((104329/125000),1)]

def box0 : Box := [((62791/500000),(102671/250000)), ((3881/31250),(118781/250000)), ((605227/1000000),(86473/100000)), ((484777/1000000),(101629/125000)), ((605227/1000000),(86473/100000)), ((589319/1000000),(874421/1000000)), ((352967/1000000),(680679/1000000)), ((218507/1000000),(275097/500000)), ((299697/1000000),(314201/500000)), ((303919/500000),(434109/500000)), ((778599/1000000),1), ((7849/62500),(226889/500000)), ((3881/31250),(89371/200000)), ((823991/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62791/500000)⟩, ⟨1,1,true,(3881/31250)⟩, ⟨2,0,false,(102671/250000)⟩, ⟨2,5,true,(589319/1000000)⟩, ⟨3,3,true,(484777/1000000)⟩, ⟨3,11,false,(226889/500000)⟩, ⟨4,12,true,(3881/31250)⟩, ⟨5,11,true,(7849/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62791/500000),(102671/250000)), ((3881/31250),(59189/125000)), ((605227/1000000),(432359/500000)), ((484777/1000000),(201723/250000)), ((308323/500000),(86473/100000)), ((589319/1000000),(874421/1000000)), ((352967/1000000),(680679/1000000)), ((218507/1000000),(275097/500000)), ((299697/1000000),(314201/500000)), ((303919/500000),(434109/500000)), ((780591/1000000),1), ((7849/62500),(220353/500000)), ((3881/31250),(217283/500000)), ((414101/500000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(59189/125000)⟩, ⟨7,12,false,(217283/500000)⟩, ⟨7,13,true,(414101/500000)⟩, ⟨8,2,false,(432359/500000)⟩, ⟨8,10,true,(780591/1000000)⟩, ⟨9,3,false,(201723/250000)⟩, ⟨10,4,true,(308323/500000)⟩, ⟨11,11,false,(220353/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62791/500000),(102671/250000)), ((3881/31250),(58273/125000)), ((605227/1000000),(432359/500000)), ((484777/1000000),(802863/1000000)), ((308323/500000),(86473/100000)), ((589319/1000000),(874421/1000000)), ((352967/1000000),(170011/250000)), ((218507/1000000),(275097/500000)), ((153851/500000),(309039/500000)), ((38539/62500),(214533/250000)), ((780591/1000000),1), ((7849/62500),(220353/500000)), ((3881/31250),(217283/500000)), ((833399/1000000),1)]
def cutGroup2 : List Cut := [⟨12,3,false,(802863/1000000)⟩, ⟨13,13,true,(833399/1000000)⟩, ⟨14,1,false,(58273/125000)⟩, ⟨15,9,false,(214533/250000)⟩, ⟨16,6,false,(170011/250000)⟩, ⟨17,8,true,(153851/500000)⟩, ⟨18,9,true,(38539/62500)⟩, ⟨19,8,false,(309039/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62791/500000),(102671/250000)), ((3881/31250),(58273/125000)), ((308323/500000),(431343/500000)), ((484777/1000000),(802863/1000000)), ((308323/500000),(431343/500000)), ((589319/1000000),(874421/1000000)), ((91513/250000),(135539/200000)), ((109291/500000),(268879/500000)), ((153851/500000),(309039/500000)), ((38539/62500),(214533/250000)), ((780591/1000000),1), ((7849/62500),(220353/500000)), ((3881/31250),(217283/500000)), ((833399/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,true,(109291/500000)⟩, ⟨21,6,false,(135539/200000)⟩, ⟨22,6,true,(91513/250000)⟩, ⟨23,7,false,(268879/500000)⟩, ⟨24,2,true,(308323/500000)⟩, ⟨24,4,false,(432359/500000)⟩, ⟨25,2,false,(431343/500000)⟩, ⟨26,4,false,(431343/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125941/1000000),(409233/1000000)), ((12431/100000),(58273/125000)), ((308323/500000),(431343/500000)), ((242419/500000),(802863/1000000)), ((308323/500000),(431343/500000)), ((590777/1000000),(874069/1000000)), ((91513/250000),(135539/200000)), ((109291/500000),(268879/500000)), ((153851/500000),(309039/500000)), ((38539/62500),(214533/250000)), ((780591/1000000),1), ((7849/62500),(220353/500000)), ((497/4000),(217283/500000)), ((833399/1000000),1)]
def cutGroup4 : List Cut := [⟨27,5,false,(874069/1000000)⟩, ⟨28,12,true,(497/4000)⟩, ⟨29,1,true,(497/4000)⟩, ⟨0,0,true,(125941/1000000)⟩, ⟨1,1,true,(12431/100000)⟩, ⟨2,0,false,(409233/1000000)⟩, ⟨2,5,true,(590777/1000000)⟩, ⟨3,3,true,(242419/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125941/1000000),(409233/1000000)), ((12431/100000),(58273/125000)), ((308323/500000),(215653/250000)), ((242419/500000),(801957/1000000)), ((618717/1000000),(431343/500000)), ((590777/1000000),(874069/1000000)), ((91513/250000),(135539/200000)), ((109291/500000),(268879/500000)), ((153851/500000),(309039/500000)), ((38539/62500),(214533/250000)), ((792621/1000000),1), ((1968/15625),(434237/1000000)), ((12431/100000),(217201/500000)), ((833399/1000000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(12431/100000)⟩, ⟨5,11,true,(1968/15625)⟩, ⟨7,12,false,(217201/500000)⟩, ⟨8,2,false,(215653/250000)⟩, ⟨8,10,true,(792621/1000000)⟩, ⟨9,3,false,(801957/1000000)⟩, ⟨10,4,true,(618717/1000000)⟩, ⟨11,11,false,(434237/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125941/1000000),(409233/1000000)), ((12431/100000),(229697/500000)), ((308323/500000),(215653/250000)), ((242419/500000),(641/800)), ((618717/1000000),(431343/500000)), ((590777/1000000),(13657/15625)), ((91513/250000),(135093/200000)), ((109291/500000),(268879/500000)), ((15391/50000),(309039/500000)), ((309149/500000),(171297/200000)), ((792621/1000000),1), ((1968/15625),(434237/1000000)), ((12431/100000),(217201/500000)), ((834267/1000000),1)]
def cutGroup6 : List Cut := [⟨12,3,false,(641/800)⟩, ⟨13,13,true,(834267/1000000)⟩, ⟨30,5,false,(13657/15625)⟩, ⟨14,1,false,(229697/500000)⟩, ⟨15,9,false,(171297/200000)⟩, ⟨16,6,false,(135093/200000)⟩, ⟨17,8,true,(15391/50000)⟩, ⟨18,9,true,(309149/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31491/250000),(409233/1000000)), ((12431/100000),(229697/500000)), ((618717/1000000),(215653/250000)), ((242419/500000),(641/800)), ((618717/1000000),(215653/250000)), ((590777/1000000),(13657/15625)), ((73243/200000),(135093/200000)), ((43789/200000),(13431/25000)), ((15391/50000),(614639/1000000)), ((309149/500000),(171297/200000)), ((792621/1000000),1), ((31491/250000),(434237/1000000)), ((12431/100000),(217201/500000)), ((834267/1000000),1)]
def cutGroup7 : List Cut := [⟨19,8,false,(614639/1000000)⟩, ⟨20,7,true,(43789/200000)⟩, ⟨22,6,true,(73243/200000)⟩, ⟨23,7,false,(13431/25000)⟩, ⟨24,2,true,(618717/1000000)⟩, ⟨24,4,false,(215653/250000)⟩, ⟨31,0,true,(31491/250000)⟩, ⟨32,11,true,(31491/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(229697/500000)), ((618717/1000000),(862281/1000000)), ((242419/500000),(641/800)), ((618717/1000000),(862281/1000000)), ((590777/1000000),(873979/1000000)), ((73243/200000),(135093/200000)), ((43789/200000),(13431/25000)), ((15391/50000),(614639/1000000)), ((309149/500000),(171297/200000)), ((792621/1000000),1), ((31491/250000),(434237/1000000)), ((124329/1000000),(217201/500000)), ((834267/1000000),1)]
def cutGroup8 : List Cut := [⟨25,2,false,(862281/1000000)⟩, ⟨26,4,false,(862281/1000000)⟩, ⟨27,5,false,(873979/1000000)⟩, ⟨28,12,true,(124329/1000000)⟩, ⟨29,1,true,(124329/1000000)⟩, ⟨0,0,true,(15753/125000)⟩, ⟨1,1,true,(124339/1000000)⟩, ⟨2,0,false,(16357/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(229697/500000)), ((618717/1000000),(215567/250000)), ((242609/500000),(160213/200000)), ((618717/1000000),(862281/1000000)), ((295539/500000),(873979/1000000)), ((73243/200000),(135093/200000)), ((43789/200000),(13431/25000)), ((15391/50000),(614639/1000000)), ((309149/500000),(171297/200000)), ((198689/250000),1), ((63013/500000),(434237/1000000)), ((124339/1000000),(27133/62500)), ((834267/1000000),1)]
def cutGroup9 : List Cut := [⟨2,5,true,(295539/500000)⟩, ⟨3,3,true,(242609/500000)⟩, ⟨4,12,true,(124339/1000000)⟩, ⟨5,11,true,(63013/500000)⟩, ⟨7,12,false,(27133/62500)⟩, ⟨8,2,false,(215567/250000)⟩, ⟨8,10,true,(198689/250000)⟩, ⟨9,3,false,(160213/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(229137/500000)), ((618717/1000000),(215567/250000)), ((242609/500000),(400471/500000)), ((15477/25000),(862281/1000000)), ((295539/500000),(873979/1000000)), ((73243/200000),(67411/100000)), ((43789/200000),(13431/25000)), ((307849/1000000),(614639/1000000)), ((309149/500000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((104329/125000),1)]
def cutGroup10 : List Cut := [⟨10,4,true,(15477/25000)⟩, ⟨11,11,false,(433059/1000000)⟩, ⟨12,3,false,(400471/500000)⟩, ⟨13,13,true,(104329/125000)⟩, ⟨14,1,false,(229137/500000)⟩, ⟨15,9,false,(171191/200000)⟩, ⟨16,6,false,(67411/100000)⟩, ⟨17,8,true,(307849/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(229137/500000)), ((15477/25000),(431103/500000)), ((242609/500000),(400471/500000)), ((15477/25000),(215567/250000)), ((295539/500000),(873979/1000000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((104329/125000),1)]
def cutGroup11 : List Cut := [⟨18,9,true,(154753/250000)⟩, ⟨19,8,false,(306877/500000)⟩, ⟨20,7,true,(13689/62500)⟩, ⟨22,6,true,(366253/1000000)⟩, ⟨23,7,false,(268569/500000)⟩, ⟨24,2,true,(15477/25000)⟩, ⟨24,4,false,(215567/250000)⟩, ⟨25,2,false,(431103/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,4,false,(431103/500000)⟩, ⟨27,5,false,(436981/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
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
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  exact coordinate_bounds p hbox hs hstate90


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmpm
