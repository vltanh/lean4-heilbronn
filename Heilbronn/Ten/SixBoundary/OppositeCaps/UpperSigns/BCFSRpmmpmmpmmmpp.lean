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

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((171934635699491/251000000000000))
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

def seeds : List Endpoint := [⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26169394443/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (85385581097363/125500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (4926874501581/31375000000000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (118187403119/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (171002837699491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((171002837699491/251000000000000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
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
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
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
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 5 2 6 8 9
def clause : Clause := [[(-1,[268, 459]), (-1,[689, 245]), (1,[289, 456]), (-1,[269, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (-1,[256, 89]), (1,[56, 289]), (-1,[26, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (-1,[379, 189]), (1,[389, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [[(-1,[23, 167]), (1,[123, 67]), (-1,[13, 267]), (-1,[12, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨9,5,6,7,8⟩
def clause : Clause := [[(-1,[569, 789]), (1,[579, 689]), (-1,[589, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 76, 31], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [58, 49, 40], ⟨349, true, (343031/1000000)⟩⟩, ⟨.polynomial 2, [9, 54, 40], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [98, 86, 95, 92, 32], ⟨13, true, (55269/500000)⟩⟩, ⟨.polynomial 4, [96, 79, 94, 81, 24], ⟨29, true, (243/2500)⟩⟩, ⟨.polynomial 5, [100, 65, 0, 76, 21], ⟨28, true, (97719/1000000)⟩⟩, ⟨.polynomial 6, [100, 68, 98, 71, 20], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [102, 62, 3, 81, 34], ⟨123, true, (54411/500000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (54411/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (97719/1000000)⟩, ⟨29, true, (243/2500)⟩, ⟨13, true, (55269/500000)⟩, ⟨357, false, (100899/200000)⟩, ⟨349, true, (343031/1000000)⟩, ⟨69, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 57, 6, 61, 13], ⟨346, true, (105957/1000000)⟩⟩, ⟨.polynomial 9, [64, 58, 63, 62, 14], ⟨356, true, (132101/1000000)⟩⟩, ⟨.polynomial 10, [76, 53, 75, 54, 25], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [69, 55, 67, 57, 19], ⟨148, true, (141657/1000000)⟩⟩, ⟨.polynomial 12, [101, 58, 95, 71, 19], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 13, [102, 51, 95, 68, 36], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 14, [106, 69, 97, 6, 26], ⟨13, true, (28559/250000)⟩⟩, ⟨.polynomial 15, [107, 61, 98, 83, 27], ⟨14, true, (189999/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (189999/1000000)⟩, ⟨13, true, (28559/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (141657/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (132101/1000000)⟩, ⟨346, true, (105957/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 47, 92, 56, 15], ⟨468, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [104, 55, 99, 69, 14], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [12, 65, 93, 89, 27], ⟨38, true, (104741/1000000)⟩⟩, ⟨.polynomial 19, [13, 50, 95, 79, 38], ⟨268, true, (104741/1000000)⟩⟩, ⟨.polynomial 20, [91, 9, 80, 76, 24], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 21, [14, 62, 98, 86, 45], ⟨129, true, (55617/500000)⟩⟩, ⟨.polynomial 22, [108, 52, 97, 70, 26], ⟨79, true, (131143/1000000)⟩⟩, ⟨.polynomial 23, [103, 12, 98, 66, 47], ⟨589, true, (7011/62500)⟩⟩]
def state2 : List Endpoint := [⟨589, true, (7011/62500)⟩, ⟨79, true, (131143/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨268, true, (104741/1000000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨468, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 54, 84, 72, 28], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 25, [55, 114, 72, 107, 73, 106, 46], ⟨378, true, (30653/200000)⟩⟩, ⟨.polynomial 26, [85, 8, 72, 113, 84, 108, 33], ⟨47, true, (74857/500000)⟩⟩, ⟨.polynomial 27, [91, 102, 63, 21, 90, 103, 49], ⟨269, true, (26869/200000)⟩⟩, ⟨.polynomial 28, [104, 91, 59, 121, 103, 92, 39], ⟨69, true, (10509/62500)⟩⟩, ⟨.polynomial 29, [84, 120, 112, 102, 14, 93, 56], ⟨126, true, (721/6250)⟩⟩, ⟨.polynomial 30, [14, 20, 109, 89, 115, 85, 57], ⟨146, true, (7211/62500)⟩⟩, ⟨.polynomial 31, [114, 79, 69, 117, 113, 82, 37], ⟨17, true, (6461/62500)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (6461/62500)⟩, ⟨146, true, (7211/62500)⟩, ⟨126, true, (721/6250)⟩, ⟨69, true, (10509/62500)⟩, ⟨269, true, (26869/200000)⟩, ⟨47, true, (74857/500000)⟩, ⟨378, true, (30653/200000)⟩, ⟨279, true, (131143/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨17, true, (6461/62500)⟩, ⟨146, true, (7211/62500)⟩, ⟨126, true, (721/6250)⟩, ⟨69, true, (10509/62500)⟩, ⟨269, true, (26869/200000)⟩, ⟨47, true, (74857/500000)⟩, ⟨378, true, (30653/200000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨589, true, (7011/62500)⟩, ⟨79, true, (131143/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨268, true, (104741/1000000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨468, true, (102863/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (141657/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (132101/1000000)⟩, ⟨346, true, (105957/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (97719/1000000)⟩, ⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 25, 26, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 87, 88, 90, 91, 92, 93, 96, 97, 99, 101, 103, 104, 107, 108, 109, 110, 114, 116, 117, 120, 121, 123, 124, 125, 126, 127] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [12, 60, 49, 78, 4, 61, 30], ⟨456, true, (114177/1000000)⟩⟩, ⟨.polynomial 33, [49, 2, 50, 60, 51, 18, 26], ⟨678, true, (94501/1000000)⟩⟩, ⟨.polynomial 34, [95, 55, 78, 87, 23, 64, 45], ⟨257, true, (119271/1000000)⟩⟩, ⟨.polynomial 35, [89, 54, 21, 3, 84, 62, 46], ⟨178, true, (1889/15625)⟩⟩, ⟨.polynomial 36, [26, 54, 85, 78, 25, 2, 34], ⟨67, true, (19027/200000)⟩⟩, ⟨.polynomial 37, [97, 54, 80, 86, 95, 13, 35], ⟨56, true, (7041/50000)⟩⟩, ⟨.polynomial 38, [94, 93, 26], ⟨34, true, (291957/1000000)⟩⟩, ⟨.polynomial 39, [94, 89, 21], ⟨48, true, (288863/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (288863/1000000)⟩, ⟨34, true, (291957/1000000)⟩, ⟨56, true, (7041/50000)⟩, ⟨67, true, (19027/200000)⟩, ⟨178, true, (1889/15625)⟩, ⟨257, true, (119271/1000000)⟩, ⟨678, true, (94501/1000000)⟩, ⟨456, true, (114177/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [93, 8, 63], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 41, [4, 91, 7], ⟨78, true, (70659/250000)⟩⟩, ⟨.polynomial 42, [19, 49, 58], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 43, [88, 86, 10], ⟨245, true, (300177/1000000)⟩⟩, ⟨.polynomial 44, [9, 19, 65], ⟨259, true, (171707/500000)⟩⟩, ⟨.polynomial 45, [87, 25, 11], ⟨278, true, (146121/500000)⟩⟩, ⟨.polynomial 46, [21, 44, 62], ⟨278, false, (10193/15625)⟩⟩, ⟨.polynomial 47, [30, 79, 68], ⟨359, true, (358429/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (358429/1000000)⟩, ⟨278, false, (10193/15625)⟩, ⟨278, true, (146121/500000)⟩, ⟨259, true, (171707/500000)⟩, ⟨245, true, (300177/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨78, true, (70659/250000)⟩, ⟨15, true, (9043/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [22, 80, 64], ⟨389, true, (67853/200000)⟩⟩, ⟨.polynomial 49, [13, 68, 65], ⟨189, true, (19181/62500)⟩⟩, ⟨.polynomial 50, [16, 68, 66], ⟨689, true, (280501/1000000)⟩⟩, ⟨.polynomial 51, [76, 44], ⟨146, true, (135131/1000000)⟩⟩, ⟨.polynomial 52, [11], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 53, [84], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 54, [91], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 43, 110, 111, 14, 92, 86], ⟨156, true, (81759/250000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (81759/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (135131/1000000)⟩, ⟨689, true, (280501/1000000)⟩, ⟨189, true, (19181/62500)⟩, ⟨389, true, (67853/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 44, 111, 112, 109, 39, 86], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [72, 45, 112, 113, 25, 92, 84], ⟨167, true, (115263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 45, 20, 114, 18, 96, 87], ⟨468, true, (122519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [71, 0, 109, 114, 110, 85, 9], ⟨169, true, (14239/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 83, 28, 113, 21, 100, 99], ⟨347, true, (95737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [71, 84, 29, 114, 21, 90, 46], ⟨478, true, (25491/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 83, 39, 115, 123, 18, 106], ⟨247, true, (170843/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 84, 40, 116, 121, 106, 35], ⟨267, true, (3953/40000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (3953/40000)⟩, ⟨247, true, (170843/500000)⟩, ⟨478, true, (25491/200000)⟩, ⟨347, true, (95737/500000)⟩, ⟨169, true, (14239/100000)⟩, ⟨468, true, (122519/1000000)⟩, ⟨167, true, (115263/1000000)⟩, ⟨567, true, (101939/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [21, 30, 114, 27, 126, 112, 111], ⟨236, true, (29879/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [72, 14, 36, 115, 55, 106], ⟨268, true, (104909/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [73, 82, 43, 24, 50, 95, 94], ⟨457, true, (105193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [73, 54, 110, 2, 126, 14, 26], ⟨16, true, (148423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [73, 102, 4, 3, 24, 108, 1], ⟨456, true, (13541/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 0, 112, 114, 113, 24], ⟨269, true, (5593/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 95, 0, 115, 117, 108, 21], ⟨368, true, (119129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 95, 46, 8, 118, 109, 22], ⟨378, true, (94501/500000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (94501/500000)⟩, ⟨368, true, (119129/1000000)⟩, ⟨269, true, (5593/40000)⟩, ⟨456, true, (13541/100000)⟩, ⟨16, true, (148423/1000000)⟩, ⟨457, true, (105193/1000000)⟩, ⟨268, true, (104909/1000000)⟩, ⟨236, true, (29879/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨378, true, (94501/500000)⟩, ⟨368, true, (119129/1000000)⟩, ⟨269, true, (5593/40000)⟩, ⟨16, true, (148423/1000000)⟩, ⟨268, true, (104909/1000000)⟩, ⟨236, true, (29879/250000)⟩, ⟨267, true, (3953/40000)⟩, ⟨247, true, (170843/500000)⟩, ⟨478, true, (25491/200000)⟩, ⟨347, true, (95737/500000)⟩, ⟨169, true, (14239/100000)⟩, ⟨468, true, (122519/1000000)⟩, ⟨167, true, (115263/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨156, true, (81759/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨146, true, (135131/1000000)⟩, ⟨689, true, (280501/1000000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨278, false, (10193/15625)⟩, ⟨278, true, (146121/500000)⟩, ⟨245, true, (300177/1000000)⟩, ⟨48, true, (288863/1000000)⟩, ⟨34, true, (291957/1000000)⟩, ⟨178, true, (1889/15625)⟩, ⟨678, true, (94501/1000000)⟩, ⟨126, true, (721/6250)⟩, ⟨47, true, (74857/500000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨79, true, (131143/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (132101/1000000)⟩, ⟨346, true, (105957/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 32, 33, 36, 38, 42, 45, 47, 49, 50, 51, 53, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 108, 110, 111, 112, 115, 117, 119, 121, 122, 123, 124, 125, 127, 129, 131, 132, 133, 134] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 64, 4, 28, 7, 70, 8], ⟨467, true, (125359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [22, 28, 5, 7, 39, 32, 85], ⟨69, true, (9861/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 21, 4, 6, 25, 74, 73], ⟨456, true, (79651/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 64, 33, 25, 26, 75, 74], ⟨457, true, (57491/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 22, 81, 41, 98, 97, 95], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [21, 23, 82, 42, 48, 40, 44], ⟨689, false, (146509/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 20, 83, 42, 96, 23], ⟨36, true, (99813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [50, 68, 81, 7, 24, 94, 93], ⟨17, true, (144537/1000000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (144537/1000000)⟩, ⟨36, true, (99813/1000000)⟩, ⟨689, false, (146509/250000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨457, true, (57491/500000)⟩, ⟨456, true, (79651/500000)⟩, ⟨69, true, (9861/50000)⟩, ⟨467, true, (125359/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [51, 69, 82, 8, 42, 60], ⟨78, false, (125221/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [52, 70, 83, 9, 92, 55], ⟨278, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [52, 77, 80, 6, 103, 102, 101], ⟨27, true, (137081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 78, 81, 7, 36, 101, 28], ⟨37, true, (82381/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 75, 80, 82, 101, 15, 10], ⟨67, true, (15143/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 76, 81, 83, 37, 100, 97], ⟨78, true, (176951/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 77, 82, 84, 25, 78, 33], ⟨678, true, (6563/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [54, 76, 78, 41, 88, 87, 86], ⟨457, true, (11839/100000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (11839/100000)⟩, ⟨678, true, (6563/50000)⟩, ⟨78, true, (176951/500000)⟩, ⟨67, true, (15143/125000)⟩, ⟨37, true, (82381/250000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨278, false, (627687/1000000)⟩, ⟨78, false, (125221/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [10, 77, 78, 1, 14, 100], ⟨79, true, (14143/100000)⟩⟩, ⟨.polynomial 55, [4, 79], ⟨89, true, (360497/500000)⟩⟩, ⟨.polynomial 56, [24, 80], ⟨249, true, (27947/40000)⟩⟩, ⟨.polynomial 57, [25, 81], ⟨289, true, (27947/40000)⟩⟩, ⟨.polynomial 58, [96, 33], ⟨135, true, (701789/1000000)⟩⟩, ⟨.polynomial 59, [16, 110, 103], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 60, [15, 20, 97], ⟨39, true, (390033/1000000)⟩⟩, ⟨.polynomial 61, [112, 108, 34], ⟨48, true, (308519/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (308519/1000000)⟩, ⟨39, true, (390033/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (701789/1000000)⟩, ⟨289, true, (27947/40000)⟩, ⟨249, true, (27947/40000)⟩, ⟨89, true, (360497/500000)⟩, ⟨79, true, (14143/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [53, 7, 92], ⟨49, true, (24009/62500)⟩⟩, ⟨.polynomial 63, [113, 17, 92], ⟨15, true, (330537/1000000)⟩⟩, ⟨.polynomial 64, [29, 111, 90], ⟨18, true, (334423/1000000)⟩⟩, ⟨.polynomial 65, [32, 33, 103], ⟨237, true, (311341/1000000)⟩⟩, ⟨.polynomial 66, [33, 30, 103], ⟨239, true, (352341/1000000)⟩⟩, ⟨.polynomial 67, [111, 110, 26], ⟨245, true, (172651/500000)⟩⟩, ⟨.polynomial 1, [39, 104, 98], ⟨349, true, (188737/500000)⟩⟩, ⟨.polynomial 68, [108, 107, 43], ⟨137, true, (301263/1000000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (301263/1000000)⟩, ⟨349, true, (188737/500000)⟩, ⟨245, true, (172651/500000)⟩, ⟨239, true, (352341/1000000)⟩, ⟨237, true, (311341/1000000)⟩, ⟨18, true, (334423/1000000)⟩, ⟨15, true, (330537/1000000)⟩, ⟨49, true, (24009/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨137, true, (301263/1000000)⟩, ⟨349, true, (188737/500000)⟩, ⟨245, true, (172651/500000)⟩, ⟨239, true, (352341/1000000)⟩, ⟨237, true, (311341/1000000)⟩, ⟨18, true, (334423/1000000)⟩, ⟨15, true, (330537/1000000)⟩, ⟨49, true, (24009/62500)⟩, ⟨48, true, (308519/1000000)⟩, ⟨39, true, (390033/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (701789/1000000)⟩, ⟨289, true, (27947/40000)⟩, ⟨249, true, (27947/40000)⟩, ⟨89, true, (360497/500000)⟩, ⟨457, true, (11839/100000)⟩, ⟨678, true, (6563/50000)⟩, ⟨78, true, (176951/500000)⟩, ⟨67, true, (15143/125000)⟩, ⟨37, true, (82381/250000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨278, false, (627687/1000000)⟩, ⟨78, false, (125221/200000)⟩, ⟨17, true, (144537/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨456, true, (79651/500000)⟩, ⟨69, true, (9861/50000)⟩, ⟨467, true, (125359/1000000)⟩, ⟨378, true, (94501/500000)⟩, ⟨368, true, (119129/1000000)⟩, ⟨236, true, (29879/250000)⟩, ⟨267, true, (3953/40000)⟩, ⟨247, true, (170843/500000)⟩, ⟨169, true, (14239/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨359, true, (358429/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 37, 38, 39, 42, 47, 48, 49, 52, 64, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [77, 29, 65], ⟨138, true, (305129/1000000)⟩⟩, ⟨.polynomial 70, [78, 76, 34], ⟨139, true, (32839/100000)⟩⟩, ⟨.polynomial 71, [30, 76, 64], ⟨389, true, (187501/500000)⟩⟩, ⟨.polynomial 72, [18, 74, 71], ⟨145, true, (30439/100000)⟩⟩, ⟨.polynomial 73, [31, 73, 67], ⟨469, true, (311359/1000000)⟩⟩, ⟨.polynomial 74, [21, 68, 67], ⟨689, true, (15863/50000)⟩⟩, ⟨.polynomial 5, [96, 18, 46, 89, 58], ⟨28, true, (49521/500000)⟩⟩, ⟨.polynomial 6, [17, 45, 96, 20, 58], ⟨29, true, (14073/125000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (14073/125000)⟩, ⟨28, true, (49521/500000)⟩, ⟨689, true, (15863/50000)⟩, ⟨469, true, (311359/1000000)⟩, ⟨145, true, (30439/100000)⟩, ⟨389, true, (187501/500000)⟩, ⟨139, true, (32839/100000)⟩, ⟨138, true, (305129/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [91, 21, 11, 47, 56], ⟨234, true, (117481/1000000)⟩⟩, ⟨.polynomial 76, [89, 8, 87, 20, 44], ⟨358, true, (14279/100000)⟩⟩, ⟨.polynomial 9, [21, 85, 47, 87, 56], ⟨356, true, (71971/500000)⟩⟩, ⟨.polynomial 77, [2, 84, 13, 89, 45], ⟨248, true, (140649/1000000)⟩⟩, ⟨.polynomial 78, [90, 84, 13, 85, 46], ⟨489, true, (142987/1000000)⟩⟩, ⟨.polynomial 12, [101, 9, 19, 93, 60], ⟨45, true, (5763/25000)⟩⟩, ⟨.polynomial 13, [102, 82, 100, 25, 70], ⟨357, true, (86763/500000)⟩⟩, ⟨.polynomial 79, [26, 88, 5, 11, 57], ⟨345, true, (131413/1000000)⟩⟩]
def state14 : List Endpoint := [⟨345, true, (131413/1000000)⟩, ⟨357, true, (86763/500000)⟩, ⟨45, true, (5763/25000)⟩, ⟨489, true, (142987/1000000)⟩, ⟨248, true, (140649/1000000)⟩, ⟨356, true, (71971/500000)⟩, ⟨358, true, (14279/100000)⟩, ⟨234, true, (117481/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [9, 13, 30, 99, 64], ⟨38, true, (951/8000)⟩⟩, ⟨.polynomial 19, [10, 11, 101, 29, 70], ⟨268, true, (54991/500000)⟩⟩, ⟨.polynomial 80, [26, 12, 102, 5, 71], ⟨468, true, (31711/250000)⟩⟩, ⟨.polynomial 21, [11, 89, 104, 32, 76], ⟨129, true, (114859/1000000)⟩⟩, ⟨.polynomial 22, [29, 82, 34, 94, 65], ⟨79, true, (149747/1000000)⟩⟩, ⟨.polynomial 24, [24, 83, 33, 95, 66], ⟨279, true, (70829/500000)⟩⟩, ⟨.polynomial 81, [35, 84, 0, 9, 70], ⟨479, true, (97241/1000000)⟩⟩, ⟨.polynomial 82, [106, 49, 20, 47, 26, 107, 71], ⟨36, true, (27091/250000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (27091/250000)⟩, ⟨479, true, (97241/1000000)⟩, ⟨279, true, (70829/500000)⟩, ⟨79, true, (149747/1000000)⟩, ⟨129, true, (114859/1000000)⟩, ⟨468, true, (31711/250000)⟩, ⟨268, true, (54991/500000)⟩, ⟨38, true, (951/8000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [8, 47, 20, 43, 103, 110, 71], ⟨47, true, (91259/500000)⟩⟩, ⟨.polynomial 83, [56, 39, 88, 18, 3, 109, 47], ⟨269, true, (29911/200000)⟩⟩, ⟨.polynomial 29, [37, 50, 32, 56, 62, 107, 86], ⟨126, true, (169447/1000000)⟩⟩, ⟨.polynomial 84, [13, 104, 52, 63, 114, 38, 62], ⟨56, true, (2878/15625)⟩⟩, ⟨.polynomial 85, [115, 26, 23, 64, 35, 105, 63], ⟨69, true, (216873/1000000)⟩⟩, ⟨.polynomial 86, [17, 104, 16, 59, 42, 58, 77], ⟨346, true, (129381/1000000)⟩⟩, ⟨.polynomial 87, [41, 117, 36, 0, 66, 55, 90], ⟨146, true, (21981/125000)⟩⟩, ⟨.polynomial 88, [104, 31, 21, 102, 109, 99, 65], ⟨178, true, (163221/1000000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (163221/1000000)⟩, ⟨146, true, (21981/125000)⟩, ⟨346, true, (129381/1000000)⟩, ⟨69, true, (216873/1000000)⟩, ⟨56, true, (2878/15625)⟩, ⟨126, true, (169447/1000000)⟩, ⟨269, true, (29911/200000)⟩, ⟨47, true, (91259/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [16, 97, 28, 61, 43, 13, 67], ⟨568, true, (47677/250000)⟩⟩, ⟨.polynomial 90, [24, 95, 65, 30, 37, 20, 81], ⟨347, true, (209443/1000000)⟩⟩, ⟨.polynomial 38, [10, 121, 4], ⟨34, true, (66149/200000)⟩⟩, ⟨.polynomial 39, [122, 119, 16], ⟨48, true, (78211/250000)⟩⟩, ⟨.polynomial 91, [120, 7, 89], ⟨689, false, (283311/500000)⟩⟩, ⟨.polynomial 45, [68, 19, 53], ⟨278, true, (340067/1000000)⟩⟩, ⟨.polynomial 92, [4, 112, 15], ⟨349, true, (99921/250000)⟩⟩, ⟨.polynomial 47, [24, 113, 105], ⟨359, true, (179763/500000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (179763/500000)⟩, ⟨349, true, (99921/250000)⟩, ⟨278, true, (340067/1000000)⟩, ⟨689, false, (283311/500000)⟩, ⟨48, true, (78211/250000)⟩, ⟨34, true, (66149/200000)⟩, ⟨347, true, (209443/1000000)⟩, ⟨568, true, (47677/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨359, true, (179763/500000)⟩, ⟨349, true, (99921/250000)⟩, ⟨278, true, (340067/1000000)⟩, ⟨689, false, (283311/500000)⟩, ⟨48, true, (78211/250000)⟩, ⟨34, true, (66149/200000)⟩, ⟨568, true, (47677/250000)⟩, ⟨178, true, (163221/1000000)⟩, ⟨146, true, (21981/125000)⟩, ⟨346, true, (129381/1000000)⟩, ⟨56, true, (2878/15625)⟩, ⟨126, true, (169447/1000000)⟩, ⟨269, true, (29911/200000)⟩, ⟨47, true, (91259/500000)⟩, ⟨36, true, (27091/250000)⟩, ⟨479, true, (97241/1000000)⟩, ⟨279, true, (70829/500000)⟩, ⟨79, true, (149747/1000000)⟩, ⟨129, true, (114859/1000000)⟩, ⟨268, true, (54991/500000)⟩, ⟨38, true, (951/8000)⟩, ⟨345, true, (131413/1000000)⟩, ⟨357, true, (86763/500000)⟩, ⟨248, true, (140649/1000000)⟩, ⟨356, true, (71971/500000)⟩, ⟨29, true, (14073/125000)⟩, ⟨689, true, (15863/50000)⟩, ⟨145, true, (30439/100000)⟩, ⟨389, true, (187501/500000)⟩, ⟨137, true, (301263/1000000)⟩, ⟨245, true, (172651/500000)⟩, ⟨237, true, (311341/1000000)⟩, ⟨18, true, (334423/1000000)⟩, ⟨15, true, (330537/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (701789/1000000)⟩, ⟨249, true, (27947/40000)⟩, ⟨89, true, (360497/500000)⟩, ⟨457, true, (11839/100000)⟩, ⟨678, true, (6563/50000)⟩, ⟨78, true, (176951/500000)⟩, ⟨67, true, (15143/125000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨278, false, (627687/1000000)⟩, ⟨78, false, (125221/200000)⟩, ⟨17, true, (144537/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨456, true, (79651/500000)⟩, ⟨467, true, (125359/1000000)⟩, ⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 32, 34, 36, 37, 40, 42, 44, 45, 46, 50, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [76, 15, 71], ⟨149, true, (283241/1000000)⟩⟩, ⟨.polynomial 94, [49, 16, 71], ⟨469, true, (789/2500)⟩⟩, ⟨.polynomial 49, [9, 73, 71], ⟨189, true, (349221/1000000)⟩⟩, ⟨.polynomial 52, [36], ⟨13, true, (330537/1000000)⟩⟩, ⟨.polynomial 53, [31], ⟨134, false, (69561/100000)⟩⟩, ⟨.polynomial 54, [26], ⟨135, false, (868587/1000000)⟩⟩, ⟨.polynomial 54, [41], ⟨345, false, (298211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 16, 98, 21, 40, 42, 34], ⟨156, true, (353209/1000000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (353209/1000000)⟩, ⟨345, false, (298211/1000000)⟩, ⟨135, false, (868587/1000000)⟩, ⟨134, false, (69561/100000)⟩, ⟨13, true, (330537/1000000)⟩, ⟨189, true, (349221/1000000)⟩, ⟨469, true, (789/2500)⟩, ⟨149, true, (283241/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 17, 99, 22, 98, 30, 46], ⟨567, true, (6587/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 18, 100, 23, 54, 38, 85], ⟨167, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 34, 20, 24, 14, 93, 88], ⟨468, true, (129103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [76, 0, 99, 102, 100, 10, 8], ⟨169, true, (148141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 87, 57, 102, 58, 97, 23], ⟨267, true, (6697/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 86, 30, 103, 47, 43, 49], ⟨247, true, (368347/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [75, 87, 31, 104, 105, 61, 12], ⟨467, true, (13941/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [59, 54, 103, 56, 109, 46, 102], ⟨236, true, (125431/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (125431/1000000)⟩, ⟨467, true, (13941/100000)⟩, ⟨247, true, (368347/1000000)⟩, ⟨267, true, (6697/62500)⟩, ⟨169, true, (148141/1000000)⟩, ⟨468, true, (129103/1000000)⟩, ⟨167, true, (31127/250000)⟩, ⟨567, true, (6587/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 14, 28, 102, 103, 99, 44], ⟨368, true, (122921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 32, 33, 3, 104, 100, 45], ⟨378, true, (211511/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [74, 24, 37, 103, 60, 108, 58], ⟨67, true, (16567/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [62, 58, 38, 6, 44, 36, 56], ⟨69, true, (55739/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 46, 32, 39, 50, 98, 97], ⟨456, true, (46081/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [76, 90, 37, 23, 51, 99, 98], ⟨457, true, (11977/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 30, 104, 31, 116, 56, 115], ⟨26, true, (60537/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [76, 92, 102, 5, 19, 55, 112], ⟨17, true, (31511/200000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (31511/200000)⟩, ⟨26, true, (60537/500000)⟩, ⟨457, true, (11977/100000)⟩, ⟨456, true, (46081/250000)⟩, ⟨69, true, (55739/250000)⟩, ⟨67, true, (16567/125000)⟩, ⟨378, true, (211511/1000000)⟩, ⟨368, true, (122921/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨17, true, (31511/200000)⟩, ⟨26, true, (60537/500000)⟩, ⟨457, true, (11977/100000)⟩, ⟨456, true, (46081/250000)⟩, ⟨69, true, (55739/250000)⟩, ⟨67, true, (16567/125000)⟩, ⟨378, true, (211511/1000000)⟩, ⟨368, true, (122921/1000000)⟩, ⟨236, true, (125431/1000000)⟩, ⟨467, true, (13941/100000)⟩, ⟨247, true, (368347/1000000)⟩, ⟨267, true, (6697/62500)⟩, ⟨169, true, (148141/1000000)⟩, ⟨468, true, (129103/1000000)⟩, ⟨167, true, (31127/250000)⟩, ⟨567, true, (6587/62500)⟩, ⟨156, true, (353209/1000000)⟩, ⟨345, false, (298211/1000000)⟩, ⟨135, false, (868587/1000000)⟩, ⟨134, false, (69561/100000)⟩, ⟨13, true, (330537/1000000)⟩, ⟨189, true, (349221/1000000)⟩, ⟨359, true, (179763/500000)⟩, ⟨349, true, (99921/250000)⟩, ⟨689, false, (283311/500000)⟩, ⟨34, true, (66149/200000)⟩, ⟨178, true, (163221/1000000)⟩, ⟨269, true, (29911/200000)⟩, ⟨47, true, (91259/500000)⟩, ⟨479, true, (97241/1000000)⟩, ⟨129, true, (114859/1000000)⟩, ⟨38, true, (951/8000)⟩, ⟨345, true, (131413/1000000)⟩, ⟨248, true, (140649/1000000)⟩, ⟨29, true, (14073/125000)⟩, ⟨689, true, (15863/50000)⟩, ⟨145, true, (30439/100000)⟩, ⟨89, true, (360497/500000)⟩, ⟨189, false, (171002837699491/251000000000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 29, 31, 36, 37, 39, 42, 44, 45, 47, 49, 50, 51, 61, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [42, 55, 65, 6, 31, 48], ⟨78, false, (3121/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 62, 63, 3, 26, 79, 21], ⟨37, true, (363489/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 59, 31, 64, 15, 60, 37], ⟨678, true, (138901/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [41, 58, 60, 29, 39, 67, 66], ⟨457, true, (1904/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [28, 59, 60, 1, 8, 41], ⟨79, true, (154931/1000000)⟩⟩, ⟨.polynomial 55, [10, 61], ⟨89, true, (366193/500000)⟩⟩, ⟨.polynomial 56, [17, 62], ⟨249, true, (353501/500000)⟩⟩, ⟨.polynomial 57, [18, 63], ⟨289, true, (353501/500000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (353501/500000)⟩, ⟨249, true, (353501/500000)⟩, ⟨89, true, (366193/500000)⟩, ⟨79, true, (154931/1000000)⟩, ⟨457, true, (1904/15625)⟩, ⟨678, true, (138901/1000000)⟩, ⟨37, true, (363489/1000000)⟩, ⟨78, false, (3121/5000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 58, [75, 23], ⟨135, true, (352621/500000)⟩⟩, ⟨.polynomial 59, [10, 86, 81], ⟨24, true, (153537/500000)⟩⟩, ⟨.polynomial 61, [87, 84, 23], ⟨48, true, (315103/1000000)⟩⟩, ⟨.polynomial 62, [39, 6, 40], ⟨49, true, (43469/100000)⟩⟩, ⟨.polynomial 63, [88, 12, 73], ⟨15, true, (68711/200000)⟩⟩, ⟨.polynomial 0, [61, 87, 17], ⟨689, false, (560539/1000000)⟩⟩, ⟨.polynomial 65, [22, 25, 81], ⟨237, true, (325583/1000000)⟩⟩, ⟨.polynomial 66, [23, 42, 81], ⟨239, true, (183993/500000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (183993/500000)⟩, ⟨237, true, (325583/1000000)⟩, ⟨689, false, (560539/1000000)⟩, ⟨15, true, (68711/200000)⟩, ⟨49, true, (43469/100000)⟩, ⟨48, true, (315103/1000000)⟩, ⟨24, true, (153537/500000)⟩, ⟨135, true, (352621/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [88, 87, 19], ⟨245, true, (92581/250000)⟩⟩, ⟨.polynomial 68, [85, 84, 31], ⟨137, true, (77627/250000)⟩⟩, ⟨.polynomial 69, [86, 25, 76], ⟨138, true, (308921/1000000)⟩⟩, ⟨.polynomial 70, [87, 85, 31], ⟨139, true, (334141/1000000)⟩⟩, ⟨.polynomial 71, [26, 85, 75], ⟨389, true, (397511/1000000)⟩⟩, ⟨.polynomial 72, [17, 83, 82], ⟨145, true, (19241/62500)⟩⟩, ⟨.polynomial 73, [31, 51, 78], ⟨469, true, (329651/1000000)⟩⟩, ⟨.polynomial 74, [20, 79, 78], ⟨689, true, (324901/1000000)⟩⟩]
def state23 : List Endpoint := [⟨689, true, (324901/1000000)⟩, ⟨469, true, (329651/1000000)⟩, ⟨145, true, (19241/62500)⟩, ⟨389, true, (397511/1000000)⟩, ⟨139, true, (334141/1000000)⟩, ⟨138, true, (308921/1000000)⟩, ⟨137, true, (77627/250000)⟩, ⟨245, true, (92581/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 5, [104, 16, 58, 97, 71], ⟨28, true, (4049/40000)⟩⟩, ⟨.polynomial 6, [15, 55, 104, 18, 71], ⟨29, true, (14407/125000)⟩⟩, ⟨.polynomial 75, [99, 19, 10, 59, 70], ⟨234, true, (67033/500000)⟩⟩, ⟨.polynomial 95, [81, 46, 47, 59, 18], ⟨34, false, (200733/250000)⟩⟩, ⟨.polynomial 76, [60, 9, 97, 19, 47], ⟨358, true, (19081/125000)⟩⟩, ⟨.polynomial 9, [20, 95, 51, 97, 72], ⟨356, true, (1807/12500)⟩⟩, ⟨.polynomial 77, [3, 94, 13, 99, 47], ⟨248, true, (78649/500000)⟩⟩, ⟨.polynomial 78, [100, 94, 54, 95, 48], ⟨489, true, (9603/62500)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (9603/62500)⟩, ⟨248, true, (78649/500000)⟩, ⟨356, true, (1807/12500)⟩, ⟨358, true, (19081/125000)⟩, ⟨34, false, (200733/250000)⟩, ⟨234, true, (67033/500000)⟩, ⟨29, true, (14407/125000)⟩, ⟨28, true, (4049/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [110, 10, 19, 64, 50], ⟨45, true, (239711/1000000)⟩⟩, ⟨.polynomial 13, [111, 94, 109, 24, 84], ⟨357, true, (174013/1000000)⟩⟩, ⟨.polynomial 79, [25, 98, 5, 12, 73], ⟨345, true, (136067/1000000)⟩⟩, ⟨.polynomial 96, [6, 98, 57, 99, 52], ⟨589, true, (79863/500000)⟩⟩, ⟨.polynomial 97, [56, 52, 23, 104, 54], ⟨16, true, (42799/250000)⟩⟩, ⟨.polynomial 98, [57, 98, 24, 19, 55], ⟨17, true, (79103/500000)⟩⟩, ⟨.polynomial 80, [27, 14, 112, 6, 86], ⟨468, true, (26621/200000)⟩⟩, ⟨.polynomial 99, [13, 60, 114, 31, 87], ⟨129, true, (120937/1000000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (120937/1000000)⟩, ⟨468, true, (26621/200000)⟩, ⟨17, true, (79103/500000)⟩, ⟨16, true, (42799/250000)⟩, ⟨589, true, (79863/500000)⟩, ⟨345, true, (136067/1000000)⟩, ⟨357, true, (174013/1000000)⟩, ⟨45, true, (239711/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 100, [44, 95, 34, 96, 26], ⟨79, true, (79251/500000)⟩⟩, ⟨.polynomial 24, [25, 96, 33, 106, 83], ⟨279, true, (144889/1000000)⟩⟩, ⟨.polynomial 81, [35, 97, 0, 10, 86], ⟨479, true, (50207/500000)⟩⟩, ⟨.polynomial 82, [116, 47, 22, 44, 27, 117, 87], ⟨36, true, (117611/1000000)⟩⟩, ⟨.polynomial 26, [9, 6, 22, 42, 114, 120, 62], ⟨47, true, (200449/1000000)⟩⟩, ⟨.polynomial 83, [56, 39, 101, 20, 3, 119, 44], ⟨269, true, (20299/125000)⟩⟩, ⟨.polynomial 29, [37, 47, 33, 54, 66, 117, 100], ⟨126, true, (90827/500000)⟩⟩, ⟨.polynomial 101, [111, 55, 18, 119, 116, 118, 64], ⟨268, true, (28931/250000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (28931/250000)⟩, ⟨126, true, (90827/500000)⟩, ⟨269, true, (20299/125000)⟩, ⟨47, true, (200449/1000000)⟩, ⟨36, true, (117611/1000000)⟩, ⟨479, true, (50207/500000)⟩, ⟨279, true, (144889/1000000)⟩, ⟨79, true, (79251/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨268, true, (28931/250000)⟩, ⟨126, true, (90827/500000)⟩, ⟨269, true, (20299/125000)⟩, ⟨47, true, (200449/1000000)⟩, ⟨36, true, (117611/1000000)⟩, ⟨479, true, (50207/500000)⟩, ⟨279, true, (144889/1000000)⟩, ⟨79, true, (79251/500000)⟩, ⟨129, true, (120937/1000000)⟩, ⟨468, true, (26621/200000)⟩, ⟨17, true, (79103/500000)⟩, ⟨16, true, (42799/250000)⟩, ⟨589, true, (79863/500000)⟩, ⟨345, true, (136067/1000000)⟩, ⟨357, true, (174013/1000000)⟩, ⟨45, true, (239711/1000000)⟩, ⟨489, true, (9603/62500)⟩, ⟨248, true, (78649/500000)⟩, ⟨356, true, (1807/12500)⟩, ⟨358, true, (19081/125000)⟩, ⟨34, false, (200733/250000)⟩, ⟨234, true, (67033/500000)⟩, ⟨29, true, (14407/125000)⟩, ⟨689, true, (324901/1000000)⟩, ⟨469, true, (329651/1000000)⟩, ⟨145, true, (19241/62500)⟩, ⟨389, true, (397511/1000000)⟩, ⟨139, true, (334141/1000000)⟩, ⟨137, true, (77627/250000)⟩, ⟨245, true, (92581/250000)⟩, ⟨237, true, (325583/1000000)⟩, ⟨15, true, (68711/200000)⟩, ⟨49, true, (43469/100000)⟩, ⟨24, true, (153537/500000)⟩, ⟨135, true, (352621/500000)⟩, ⟨289, true, (353501/500000)⟩, ⟨249, true, (353501/500000)⟩, ⟨89, true, (366193/500000)⟩, ⟨457, true, (1904/15625)⟩, ⟨678, true, (138901/1000000)⟩, ⟨78, false, (3121/5000)⟩, ⟨26, true, (60537/500000)⟩, ⟨456, true, (46081/250000)⟩, ⟨368, true, (122921/1000000)⟩, ⟨236, true, (125431/1000000)⟩, ⟨467, true, (13941/100000)⟩, ⟨247, true, (368347/1000000)⟩, ⟨267, true, (6697/62500)⟩, ⟨345, false, (298211/1000000)⟩, ⟨134, false, (69561/100000)⟩, ⟨13, true, (330537/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 35, 36, 38, 39, 40, 41, 42, 44, 45, 47, 49, 51, 55, 56, 57, 58, 59, 65, 67, 68, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 84, [15, 80, 42, 50, 89, 34, 49], ⟨56, true, (106961/500000)⟩⟩, ⟨.polynomial 102, [90, 29, 46, 51, 4, 81, 50], ⟨67, true, (33639/250000)⟩⟩, ⟨.polynomial 85, [91, 29, 26, 52, 34, 82, 51], ⟨69, true, (259431/1000000)⟩⟩, ⟨.polynomial 86, [20, 81, 19, 47, 39, 46, 59], ⟨346, true, (137829/1000000)⟩⟩, ⟨.polynomial 87, [38, 93, 35, 0, 54, 46, 70], ⟨146, true, (49591/250000)⟩⟩, ⟨.polynomial 88, [81, 33, 24, 79, 86, 78, 53], ⟨178, true, (86721/500000)⟩⟩, ⟨.polynomial 89, [19, 76, 31, 49, 40, 15, 55], ⟨568, true, (10377/50000)⟩⟩, ⟨.polynomial 90, [28, 74, 53, 33, 37, 23, 63], ⟨347, true, (238353/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (238353/1000000)⟩, ⟨568, true, (10377/50000)⟩, ⟨178, true, (86721/500000)⟩, ⟨146, true, (49591/250000)⟩, ⟨346, true, (137829/1000000)⟩, ⟨69, true, (259431/1000000)⟩, ⟨67, true, (33639/250000)⟩, ⟨56, true, (106961/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [12, 97, 4], ⟨34, true, (8711/25000)⟩⟩, ⟨.polynomial 39, [98, 95, 18], ⟨48, true, (63821/200000)⟩⟩, ⟨.polynomial 40, [98, 20, 83], ⟨15, true, (172103/500000)⟩⟩, ⟨.polynomial 103, [10, 97, 4], ⟨58, true, (257231/500000)⟩⟩, ⟨.polynomial 104, [23, 98, 82], ⟨18, true, (89299/250000)⟩⟩, ⟨.polynomial 91, [99, 73, 36], ⟨69, false, (229297/500000)⟩⟩, ⟨.polynomial 91, [100, 11, 74], ⟨689, false, (16377/31250)⟩⟩, ⟨.polynomial 45, [62, 15, 54], ⟨278, true, (361777/1000000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (361777/1000000)⟩, ⟨689, false, (16377/31250)⟩, ⟨69, false, (229297/500000)⟩, ⟨18, true, (89299/250000)⟩, ⟨58, true, (257231/500000)⟩, ⟨15, true, (172103/500000)⟩, ⟨48, true, (63821/200000)⟩, ⟨34, true, (8711/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 92, [8, 93, 21], ⟨349, true, (431767/1000000)⟩⟩, ⟨.polynomial 47, [31, 94, 88], ⟨359, true, (360013/1000000)⟩⟩, ⟨.polynomial 94, [63, 23, 86], ⟨469, true, (41603/125000)⟩⟩, ⟨.polynomial 49, [13, 88, 86], ⟨189, true, (179721/500000)⟩⟩, ⟨.polynomial 52, [9], ⟨13, true, (172103/500000)⟩⟩, ⟨.polynomial 53, [46], ⟨134, false, (43259/62500)⟩⟩, ⟨.polynomial 54, [35], ⟨135, false, (863933/1000000)⟩⟩, ⟨.polynomial 54, [57], ⟨345, false, (147379/500000)⟩⟩]
def state29 : List Endpoint := [⟨345, false, (147379/500000)⟩, ⟨135, false, (863933/1000000)⟩, ⟨134, false, (43259/62500)⟩, ⟨13, true, (172103/500000)⟩, ⟨189, true, (179721/500000)⟩, ⟨469, true, (41603/125000)⟩, ⟨359, true, (360013/1000000)⟩, ⟨349, true, (431767/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [44, 20, 113, 28, 13, 58, 49], ⟨156, true, (360123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [45, 21, 114, 29, 113, 39, 63], ⟨567, true, (10661/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [46, 22, 115, 30, 36, 54, 100], ⟨167, true, (64693/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [90, 100, 37, 115, 68, 110, 28], ⟨267, true, (13681/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 21, 114, 27, 115, 100, 8], ⟨169, true, (158029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [90, 100, 36, 117, 62, 58, 65], ⟨247, true, (189309/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [91, 101, 37, 118, 119, 72, 11], ⟨467, true, (74363/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [71, 70, 117, 29, 123, 61, 116], ⟨236, true, (31913/250000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (31913/250000)⟩, ⟨467, true, (74363/500000)⟩, ⟨247, true, (189309/500000)⟩, ⟨169, true, (158029/1000000)⟩, ⟨267, true, (13681/125000)⟩, ⟨167, true, (64693/500000)⟩, ⟨567, true, (10661/100000)⟩, ⟨156, true, (360123/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨236, true, (31913/250000)⟩, ⟨467, true, (74363/500000)⟩, ⟨247, true, (189309/500000)⟩, ⟨169, true, (158029/1000000)⟩, ⟨267, true, (13681/125000)⟩, ⟨167, true, (64693/500000)⟩, ⟨567, true, (10661/100000)⟩, ⟨156, true, (360123/1000000)⟩, ⟨345, false, (147379/500000)⟩, ⟨135, false, (863933/1000000)⟩, ⟨134, false, (43259/62500)⟩, ⟨13, true, (172103/500000)⟩, ⟨189, true, (179721/500000)⟩, ⟨469, true, (41603/125000)⟩, ⟨359, true, (360013/1000000)⟩, ⟨349, true, (431767/1000000)⟩, ⟨278, true, (361777/1000000)⟩, ⟨689, false, (16377/31250)⟩, ⟨69, false, (229297/500000)⟩, ⟨18, true, (89299/250000)⟩, ⟨58, true, (257231/500000)⟩, ⟨15, true, (172103/500000)⟩, ⟨48, true, (63821/200000)⟩, ⟨34, true, (8711/25000)⟩, ⟨178, true, (86721/500000)⟩, ⟨146, true, (49591/250000)⟩, ⟨346, true, (137829/1000000)⟩, ⟨69, true, (259431/1000000)⟩, ⟨56, true, (106961/500000)⟩, ⟨268, true, (28931/250000)⟩, ⟨269, true, (20299/125000)⟩, ⟨47, true, (200449/1000000)⟩, ⟨479, true, (50207/500000)⟩, ⟨279, true, (144889/1000000)⟩, ⟨129, true, (120937/1000000)⟩, ⟨589, true, (79863/500000)⟩, ⟨345, true, (136067/1000000)⟩, ⟨357, true, (174013/1000000)⟩, ⟨489, true, (9603/62500)⟩, ⟨248, true, (78649/500000)⟩, ⟨356, true, (1807/12500)⟩, ⟨29, true, (14407/125000)⟩, ⟨689, true, (324901/1000000)⟩, ⟨389, true, (397511/1000000)⟩, ⟨139, true, (334141/1000000)⟩, ⟨245, true, (92581/250000)⟩, ⟨24, true, (153537/500000)⟩, ⟨289, true, (353501/500000)⟩, ⟨89, true, (366193/500000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨145, false, (141211561/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 40, 44, 45, 46, 48, 49, 50, 54, 55, 58, 59, 61, 65, 67, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [58, 42, 27, 83, 22, 38], ⟨468, true, (134589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [59, 43, 28, 84, 21, 36], ⟨568, true, (207649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 15, 32, 83, 84, 80, 45], ⟨368, true, (12531/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 35, 36, 5, 85, 81, 46], ⟨378, true, (224539/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 46, 34, 33, 49, 77, 76], ⟨456, true, (195799/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 70, 38, 21, 50, 78, 77], ⟨457, true, (4897/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 31, 83, 32, 95, 52, 94], ⟨26, true, (30441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [16, 14, 84, 47, 18, 28], ⟨16, true, (45133/250000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (45133/250000)⟩, ⟨26, true, (30441/250000)⟩, ⟨457, true, (4897/40000)⟩, ⟨456, true, (195799/1000000)⟩, ⟨378, true, (224539/1000000)⟩, ⟨368, true, (12531/100000)⟩, ⟨568, true, (207649/1000000)⟩, ⟨468, true, (134589/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [60, 73, 82, 4, 19, 27, 92], ⟨17, true, (162467/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [61, 74, 83, 5, 53, 21], ⟨179, true, (46741/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 80, 81, 4, 33, 97, 21], ⟨37, true, (93891/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 1, 43, 82, 97, 3, 38], ⟨67, true, (139003/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [62, 2, 44, 83, 22, 65], ⟨137, false, (559133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 3, 45, 84, 12, 80, 55], ⟨678, true, (141253/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [31, 79, 80, 0, 41, 62], ⟨79, true, (176007/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [32, 80, 81, 1, 45, 62], ⟨279, true, (154281/1000000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (154281/1000000)⟩, ⟨79, true, (176007/1000000)⟩, ⟨678, true, (141253/1000000)⟩, ⟨137, false, (559133/1000000)⟩, ⟨67, true, (139003/1000000)⟩, ⟨37, true, (93891/250000)⟩, ⟨179, true, (46741/500000)⟩, ⟨17, true, (162467/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [4, 82], ⟨89, true, (738853/1000000)⟩⟩, ⟨.polynomial 56, [21, 83], ⟨249, true, (354649/500000)⟩⟩, ⟨.polynomial 57, [22, 84], ⟨289, true, (354649/500000)⟩⟩, ⟨.polynomial 58, [95, 25], ⟨135, true, (35323/50000)⟩⟩, ⟨.polynomial 59, [13, 106, 101], ⟨24, true, (76941/250000)⟩⟩, ⟨.polynomial 61, [107, 104, 20], ⟨48, true, (320589/1000000)⟩⟩, ⟨.polynomial 62, [53, 7, 54], ⟨49, true, (47687/100000)⟩⟩, ⟨.polynomial 63, [108, 14, 93], ⟨15, true, (348467/1000000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (348467/1000000)⟩, ⟨49, true, (47687/100000)⟩, ⟨48, true, (320589/1000000)⟩, ⟨24, true, (76941/250000)⟩, ⟨135, true, (35323/50000)⟩, ⟨289, true, (354649/500000)⟩, ⟨249, true, (354649/500000)⟩, ⟨89, true, (738853/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 105, [52, 107, 22], ⟨58, true, (514571/1000000)⟩⟩, ⟨.polynomial 106, [110, 10, 93], ⟨59, true, (362007/1000000)⟩⟩, ⟨.polynomial 107, [84, 11, 91], ⟨78, false, (9492/15625)⟩⟩, ⟨.polynomial 65, [27, 31, 103], ⟨237, true, (3301/10000)⟩⟩, ⟨.polynomial 66, [28, 58, 103], ⟨239, true, (95761/250000)⟩⟩, ⟨.polynomial 67, [110, 109, 24], ⟨245, true, (381799/1000000)⟩⟩, ⟨.polynomial 68, [107, 106, 35], ⟨137, true, (157693/500000)⟩⟩, ⟨.polynomial 69, [108, 28, 98], ⟨138, true, (31131/100000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (31131/100000)⟩, ⟨137, true, (157693/500000)⟩, ⟨245, true, (381799/1000000)⟩, ⟨239, true, (95761/250000)⟩, ⟨237, true, (3301/10000)⟩, ⟨78, false, (9492/15625)⟩, ⟨59, true, (362007/1000000)⟩, ⟨58, true, (514571/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨138, true, (31131/100000)⟩, ⟨137, true, (157693/500000)⟩, ⟨245, true, (381799/1000000)⟩, ⟨239, true, (95761/250000)⟩, ⟨237, true, (3301/10000)⟩, ⟨78, false, (9492/15625)⟩, ⟨59, true, (362007/1000000)⟩, ⟨58, true, (514571/1000000)⟩, ⟨15, true, (348467/1000000)⟩, ⟨49, true, (47687/100000)⟩, ⟨48, true, (320589/1000000)⟩, ⟨24, true, (76941/250000)⟩, ⟨135, true, (35323/50000)⟩, ⟨289, true, (354649/500000)⟩, ⟨249, true, (354649/500000)⟩, ⟨89, true, (738853/1000000)⟩, ⟨279, true, (154281/1000000)⟩, ⟨678, true, (141253/1000000)⟩, ⟨137, false, (559133/1000000)⟩, ⟨37, true, (93891/250000)⟩, ⟨179, true, (46741/500000)⟩, ⟨26, true, (30441/250000)⟩, ⟨457, true, (4897/40000)⟩, ⟨456, true, (195799/1000000)⟩, ⟨378, true, (224539/1000000)⟩, ⟨368, true, (12531/100000)⟩, ⟨236, true, (31913/250000)⟩, ⟨467, true, (74363/500000)⟩, ⟨247, true, (189309/500000)⟩, ⟨169, true, (158029/1000000)⟩, ⟨267, true, (13681/125000)⟩, ⟨567, true, (10661/100000)⟩, ⟨345, false, (147379/500000)⟩, ⟨135, false, (863933/1000000)⟩, ⟨134, false, (43259/62500)⟩, ⟨13, true, (172103/500000)⟩, ⟨359, true, (360013/1000000)⟩, ⟨349, true, (431767/1000000)⟩, ⟨689, false, (16377/31250)⟩, ⟨69, false, (229297/500000)⟩, ⟨178, true, (86721/500000)⟩, ⟨69, true, (259431/1000000)⟩, ⟨56, true, (106961/500000)⟩, ⟨269, true, (20299/125000)⟩, ⟨479, true, (50207/500000)⟩, ⟨129, true, (120937/1000000)⟩, ⟨345, true, (136067/1000000)⟩, ⟨357, true, (174013/1000000)⟩, ⟨248, true, (78649/500000)⟩, ⟨29, true, (14407/125000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109788439/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 46, 47, 49, 50, 56, 59, 60, 62, 64, 66, 68, 69, 71, 73, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 70, [77, 75, 29], ⟨139, true, (344029/1000000)⟩⟩, ⟨.polynomial 71, [25, 75, 66], ⟨389, true, (410539/1000000)⟩⟩, ⟨.polynomial 72, [24, 73, 72], ⟨145, true, (12337/40000)⟩⟩, ⟨.polynomial 73, [30, 47, 69], ⟨469, true, (17107/50000)⟩⟩, ⟨.polynomial 108, [35, 72, 70], ⟨569, true, (29261/100000)⟩⟩, ⟨.polynomial 109, [45, 25, 70], ⟨189, true, (89981/250000)⟩⟩, ⟨.polynomial 74, [23, 72, 71], ⟨689, true, (327253/1000000)⟩⟩, ⟨.polynomial 5, [96, 20, 56, 89, 64], ⟨28, true, (50919/500000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (50919/500000)⟩, ⟨689, true, (327253/1000000)⟩, ⟨189, true, (89981/250000)⟩, ⟨569, true, (29261/100000)⟩, ⟨469, true, (17107/50000)⟩, ⟨145, true, (12337/40000)⟩, ⟨389, true, (410539/1000000)⟩, ⟨139, true, (344029/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 6, [19, 53, 96, 22, 64], ⟨29, true, (29431/250000)⟩⟩, ⟨.polynomial 75, [91, 23, 12, 57, 63], ⟨234, true, (144001/1000000)⟩⟩, ⟨.polynomial 95, [74, 44, 45, 56, 22], ⟨34, false, (792437/1000000)⟩⟩, ⟨.polynomial 76, [57, 11, 89, 23, 45], ⟨358, true, (156123/1000000)⟩⟩, ⟨.polynomial 110, [24, 88, 59, 89, 30], ⟨356, true, (9153/62500)⟩⟩, ⟨.polynomial 77, [3, 86, 15, 91, 45], ⟨248, true, (20737/125000)⟩⟩, ⟨.polynomial 78, [92, 86, 51, 87, 46], ⟨489, true, (16557/100000)⟩⟩, ⟨.polynomial 12, [102, 12, 23, 61, 48], ⟨45, true, (9759/40000)⟩⟩]
def state36 : List Endpoint := [⟨45, true, (9759/40000)⟩, ⟨489, true, (16557/100000)⟩, ⟨248, true, (20737/125000)⟩, ⟨356, true, (9153/62500)⟩, ⟨358, true, (156123/1000000)⟩, ⟨34, false, (792437/1000000)⟩, ⟨234, true, (144001/1000000)⟩, ⟨29, true, (29431/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [103, 86, 101, 28, 77], ⟨357, true, (21773/125000)⟩⟩, ⟨.polynomial 79, [29, 90, 5, 14, 67], ⟨345, true, (34401/250000)⟩⟩, ⟨.polynomial 96, [6, 90, 54, 91, 50], ⟨589, true, (162847/1000000)⟩⟩, ⟨.polynomial 98, [54, 89, 27, 20, 52], ⟨17, true, (164263/1000000)⟩⟩, ⟨.polynomial 111, [41, 13, 103, 63, 59], ⟨268, true, (59911/500000)⟩⟩, ⟨.polynomial 80, [31, 14, 104, 6, 79], ⟨468, true, (8579/62500)⟩⟩, ⟨.polynomial 99, [13, 16, 106, 35, 80], ⟨129, true, (123601/1000000)⟩⟩, ⟨.polynomial 100, [64, 88, 38, 89, 61], ⟨79, true, (88577/500000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (88577/500000)⟩, ⟨129, true, (123601/1000000)⟩, ⟨468, true, (8579/62500)⟩, ⟨268, true, (59911/500000)⟩, ⟨17, true, (164263/1000000)⟩, ⟨589, true, (162847/1000000)⟩, ⟨345, true, (34401/250000)⟩, ⟨357, true, (21773/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [38, 89, 40, 9, 78], ⟨479, true, (104403/1000000)⟩⟩, ⟨.polynomial 112, [68, 90, 38, 91, 63], ⟨279, true, (154689/1000000)⟩⟩, ⟨.polynomial 113, [25, 91, 100, 20, 78], ⟨179, true, (593/6250)⟩⟩, ⟨.polynomial 114, [104, 33, 102, 35, 26, 69, 91], ⟨169, true, (3187/20000)⟩⟩, ⟨.polynomial 115, [93, 70, 21, 113, 94, 35, 87], ⟨678, true, (74383/500000)⟩⟩, ⟨.polynomial 82, [111, 70, 27, 50, 32, 112, 83], ⟨36, true, (62601/500000)⟩⟩, ⟨.polynomial 26, [12, 10, 27, 49, 109, 115, 63], ⟨47, true, (8293/40000)⟩⟩, ⟨.polynomial 83, [61, 46, 97, 23, 5, 114, 36], ⟨269, true, (86193/500000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (86193/500000)⟩, ⟨47, true, (8293/40000)⟩, ⟨36, true, (62601/500000)⟩, ⟨678, true, (74383/500000)⟩, ⟨169, true, (3187/20000)⟩, ⟨179, true, (593/6250)⟩, ⟨279, true, (154689/1000000)⟩, ⟨479, true, (104403/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 116, [25, 34, 13, 113, 27, 18, 87], ⟨568, true, (53803/250000)⟩⟩, ⟨.polynomial 29, [45, 54, 41, 59, 68, 113, 97], ⟨126, true, (92707/500000)⟩⟩, ⟨.polynomial 84, [18, 111, 57, 69, 120, 46, 68], ⟨56, true, (56269/250000)⟩⟩, ⟨.polynomial 102, [121, 36, 62, 70, 4, 112, 69], ⟨67, true, (36049/250000)⟩⟩, ⟨.polynomial 85, [122, 35, 32, 71, 45, 113, 70], ⟨69, true, (280447/1000000)⟩⟩, ⟨.polynomial 86, [23, 112, 22, 63, 51, 62, 91], ⟨346, true, (71561/500000)⟩⟩, ⟨.polynomial 87, [50, 124, 46, 0, 73, 61, 102], ⟨146, true, (208751/1000000)⟩⟩, ⟨.polynomial 88, [112, 40, 27, 110, 117, 109, 71], ⟨178, true, (178109/1000000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (178109/1000000)⟩, ⟨146, true, (208751/1000000)⟩, ⟨346, true, (71561/500000)⟩, ⟨69, true, (280447/1000000)⟩, ⟨67, true, (36049/250000)⟩, ⟨56, true, (56269/250000)⟩, ⟨126, true, (92707/500000)⟩, ⟨568, true, (53803/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨178, true, (178109/1000000)⟩, ⟨146, true, (208751/1000000)⟩, ⟨346, true, (71561/500000)⟩, ⟨69, true, (280447/1000000)⟩, ⟨67, true, (36049/250000)⟩, ⟨56, true, (56269/250000)⟩, ⟨126, true, (92707/500000)⟩, ⟨568, true, (53803/250000)⟩, ⟨269, true, (86193/500000)⟩, ⟨47, true, (8293/40000)⟩, ⟨36, true, (62601/500000)⟩, ⟨678, true, (74383/500000)⟩, ⟨169, true, (3187/20000)⟩, ⟨179, true, (593/6250)⟩, ⟨279, true, (154689/1000000)⟩, ⟨479, true, (104403/1000000)⟩, ⟨79, true, (88577/500000)⟩, ⟨129, true, (123601/1000000)⟩, ⟨468, true, (8579/62500)⟩, ⟨268, true, (59911/500000)⟩, ⟨17, true, (164263/1000000)⟩, ⟨589, true, (162847/1000000)⟩, ⟨345, true, (34401/250000)⟩, ⟨357, true, (21773/125000)⟩, ⟨489, true, (16557/100000)⟩, ⟨248, true, (20737/125000)⟩, ⟨356, true, (9153/62500)⟩, ⟨34, false, (792437/1000000)⟩, ⟨234, true, (144001/1000000)⟩, ⟨29, true, (29431/250000)⟩, ⟨145, true, (12337/40000)⟩, ⟨389, true, (410539/1000000)⟩, ⟨137, true, (157693/500000)⟩, ⟨245, true, (381799/1000000)⟩, ⟨237, true, (3301/10000)⟩, ⟨24, true, (76941/250000)⟩, ⟨135, true, (35323/50000)⟩, ⟨289, true, (354649/500000)⟩, ⟨249, true, (354649/500000)⟩, ⟨89, true, (738853/1000000)⟩, ⟨137, false, (559133/1000000)⟩, ⟨26, true, (30441/250000)⟩, ⟨457, true, (4897/40000)⟩, ⟨456, true, (195799/1000000)⟩, ⟨467, true, (74363/500000)⟩, ⟨247, true, (189309/500000)⟩, ⟨267, true, (13681/125000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 37, 38, 41, 42, 44, 51, 52, 53, 54, 55, 58, 61, 62, 63, 67, 68, 70, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [28, 62, 45, 31, 34, 24, 51], ⟨347, true, (10199/40000)⟩⟩, ⟨.polynomial 38, [11, 83, 3], ⟨34, true, (90331/250000)⟩⟩, ⟨.polynomial 39, [84, 81, 20], ⟨48, true, (5051/15625)⟩⟩, ⟨.polynomial 40, [84, 23, 70], ⟨15, true, (350263/1000000)⟩⟩, ⟨.polynomial 103, [9, 83, 11], ⟨58, true, (66661/125000)⟩⟩, ⟨.polynomial 91, [84, 8, 60], ⟨689, false, (62881/125000)⟩⟩, ⟨.polynomial 42, [22, 61, 68], ⟨78, false, (606341/1000000)⟩⟩, ⟨.polynomial 45, [53, 26, 18], ⟨278, true, (94509/250000)⟩⟩]
def state40 : List Endpoint := [⟨278, true, (94509/250000)⟩, ⟨78, false, (606341/1000000)⟩, ⟨689, false, (62881/125000)⟩, ⟨58, true, (66661/125000)⟩, ⟨15, true, (350263/1000000)⟩, ⟨48, true, (5051/15625)⟩, ⟨34, true, (90331/250000)⟩, ⟨347, true, (10199/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 117, [10, 82, 9], ⟨134, true, (444873/1000000)⟩⟩, ⟨.polynomial 47, [32, 80, 74], ⟨359, true, (45023/125000)⟩⟩, ⟨.polynomial 118, [84, 82, 22], ⟨139, true, (6907/20000)⟩⟩, ⟨.polynomial 94, [55, 26, 74], ⟨469, true, (346129/1000000)⟩⟩, ⟨.polynomial 49, [12, 25, 74], ⟨189, true, (365989/1000000)⟩⟩, ⟨.polynomial 50, [24, 76, 75], ⟨689, true, (167383/500000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (350263/1000000)⟩⟩, ⟨.polynomial 53, [45], ⟨134, false, (27663/40000)⟩⟩]
def state41 : List Endpoint := [⟨134, false, (27663/40000)⟩, ⟨13, true, (350263/1000000)⟩, ⟨689, true, (167383/500000)⟩, ⟨189, true, (365989/1000000)⟩, ⟨469, true, (346129/1000000)⟩, ⟨139, true, (6907/20000)⟩, ⟨359, true, (45023/125000)⟩, ⟨134, true, (444873/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [7], ⟨145, false, (555127/1000000)⟩⟩, ⟨.polynomial 54, [39], ⟨135, false, (215599/250000)⟩⟩, ⟨.polynomial 54, [54], ⟨345, false, (14677/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 21, 101, 29, 15, 55, 49], ⟨156, true, (181347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 22, 102, 30, 101, 43, 62], ⟨567, true, (13397/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 23, 103, 31, 41, 53, 89], ⟨167, true, (131969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 89, 42, 103, 63, 98, 28], ⟨267, true, (4403/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [80, 30, 102, 28, 103, 89, 10], ⟨169, true, (163101/1000000)⟩⟩]
def state42 : List Endpoint := [⟨169, true, (163101/1000000)⟩, ⟨267, true, (4403/40000)⟩, ⟨167, true, (131969/1000000)⟩, ⟨567, true, (13397/125000)⟩, ⟨156, true, (181347/500000)⟩, ⟨345, false, (14677/50000)⟩, ⟨135, false, (215599/250000)⟩, ⟨145, false, (555127/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 89, 40, 105, 59, 57, 62], ⟨247, true, (384217/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 90, 41, 106, 107, 68, 13], ⟨467, true, (156261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 37, 105, 30, 111, 60, 104], ⟨236, true, (64683/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [82, 13, 30, 106, 82], ⟨69, false, (448729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [83, 14, 31, 107, 25, 52], ⟨468, true, (70517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [84, 15, 32, 108, 24, 50], ⟨568, true, (220961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 18, 38, 107, 108, 105, 61], ⟨368, true, (31673/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 46, 45, 6, 109, 106, 62], ⟨378, true, (46439/200000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (46439/200000)⟩, ⟨368, true, (31673/250000)⟩, ⟨568, true, (220961/1000000)⟩, ⟨468, true, (70517/500000)⟩, ⟨69, false, (448729/1000000)⟩, ⟨236, true, (64683/500000)⟩, ⟨467, true, (156261/1000000)⟩, ⟨247, true, (384217/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 18, 40, 51, 65, 102, 101], ⟨456, true, (203303/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 95, 47, 25, 66, 103, 102], ⟨457, true, (61821/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [85, 96, 48, 26, 72, 58], ⟨479, true, (653/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 36, 109, 37, 120, 70, 119], ⟨26, true, (3047/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [18, 16, 110, 62, 21, 32], ⟨16, true, (4627/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 104, 69, 60, 22, 33], ⟨17, true, (82933/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [78, 16, 111, 112, 22, 106], ⟨146, false, (446049/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [88, 101, 110, 7, 28, 26], ⟨179, true, (23969/250000)⟩⟩]
def state44 : List Endpoint := [⟨179, true, (23969/250000)⟩, ⟨146, false, (446049/1000000)⟩, ⟨17, true, (82933/500000)⟩, ⟨16, true, (4627/25000)⟩, ⟨26, true, (3047/25000)⟩, ⟨479, true, (653/6250)⟩, ⟨457, true, (61821/500000)⟩, ⟨456, true, (203303/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨179, true, (23969/250000)⟩, ⟨146, false, (446049/1000000)⟩, ⟨17, true, (82933/500000)⟩, ⟨16, true, (4627/25000)⟩, ⟨26, true, (3047/25000)⟩, ⟨479, true, (653/6250)⟩, ⟨457, true, (61821/500000)⟩, ⟨456, true, (203303/1000000)⟩, ⟨378, true, (46439/200000)⟩, ⟨368, true, (31673/250000)⟩, ⟨568, true, (220961/1000000)⟩, ⟨468, true, (70517/500000)⟩, ⟨69, false, (448729/1000000)⟩, ⟨236, true, (64683/500000)⟩, ⟨467, true, (156261/1000000)⟩, ⟨247, true, (384217/1000000)⟩, ⟨169, true, (163101/1000000)⟩, ⟨267, true, (4403/40000)⟩, ⟨167, true, (131969/1000000)⟩, ⟨567, true, (13397/125000)⟩, ⟨156, true, (181347/500000)⟩, ⟨345, false, (14677/50000)⟩, ⟨135, false, (215599/250000)⟩, ⟨145, false, (555127/1000000)⟩, ⟨134, false, (27663/40000)⟩, ⟨13, true, (350263/1000000)⟩, ⟨689, true, (167383/500000)⟩, ⟨189, true, (365989/1000000)⟩, ⟨359, true, (45023/125000)⟩, ⟨134, true, (444873/1000000)⟩, ⟨689, false, (62881/125000)⟩, ⟨48, true, (5051/15625)⟩, ⟨34, true, (90331/250000)⟩, ⟨347, true, (10199/40000)⟩, ⟨178, true, (178109/1000000)⟩, ⟨69, true, (280447/1000000)⟩, ⟨56, true, (56269/250000)⟩, ⟨269, true, (86193/500000)⟩, ⟨47, true, (8293/40000)⟩, ⟨678, true, (74383/500000)⟩, ⟨129, true, (123601/1000000)⟩, ⟨345, true, (34401/250000)⟩, ⟨248, true, (20737/125000)⟩, ⟨29, true, (29431/250000)⟩, ⟨289, true, (354649/500000)⟩, ⟨89, true, (738853/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 37, 38, 39, 40, 43, 45, 48, 49, 51, 57, 62, 65, 69, 77, 79, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 65, 66, 6, 32, 81, 25], ⟨37, true, (95543/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 1, 6, 67, 81, 4, 36], ⟨67, true, (144283/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [49, 2, 7, 68, 26, 50], ⟨137, false, (553443/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [33, 63, 64, 42, 83, 34, 60], ⟨47, false, (225971/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [34, 64, 65, 43, 39, 49], ⟨79, true, (188441/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [35, 65, 66, 44, 42, 49], ⟨279, true, (162999/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [36, 66, 67, 45, 22, 33], ⟨179, true, (48907/500000)⟩⟩, ⟨.polynomial 55, [5, 68], ⟨89, true, (744133/1000000)⟩⟩]
def state45 : List Endpoint := [⟨89, true, (744133/1000000)⟩, ⟨179, true, (48907/500000)⟩, ⟨279, true, (162999/1000000)⟩, ⟨79, true, (188441/1000000)⟩, ⟨47, false, (225971/500000)⟩, ⟨137, false, (553443/1000000)⟩, ⟨67, true, (144283/1000000)⟩, ⟨37, true, (95543/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [25, 69], ⟨249, true, (28397/40000)⟩⟩, ⟨.polynomial 57, [26, 70], ⟨289, true, (28397/40000)⟩⟩, ⟨.polynomial 58, [81, 29], ⟨135, true, (353513/500000)⟩⟩, ⟨.polynomial 59, [15, 91, 86], ⟨24, true, (7697/25000)⟩⟩, ⟨.polynomial 61, [92, 89, 23], ⟨48, true, (163517/500000)⟩⟩, ⟨.polynomial 62, [51, 8, 18], ⟨49, true, (250123/500000)⟩⟩, ⟨.polynomial 63, [93, 16, 79], ⟨15, true, (175933/500000)⟩⟩, ⟨.polynomial 105, [51, 92, 25], ⟨58, true, (539037/1000000)⟩⟩]
def state46 : List Endpoint := [⟨58, true, (539037/1000000)⟩, ⟨15, true, (175933/500000)⟩, ⟨49, true, (250123/500000)⟩, ⟨48, true, (163517/500000)⟩, ⟨24, true, (7697/25000)⟩, ⟨135, true, (353513/500000)⟩, ⟨289, true, (28397/40000)⟩, ⟨249, true, (28397/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 107, [69, 11, 76], ⟨78, false, (297527/500000)⟩⟩, ⟨.polynomial 65, [30, 34, 88], ⟨237, true, (332441/1000000)⟩⟩, ⟨.polynomial 66, [31, 55, 88], ⟨239, true, (6168/15625)⟩⟩, ⟨.polynomial 67, [94, 93, 26], ⟨245, true, (389303/1000000)⟩⟩, ⟨.polynomial 1, [53, 89, 25], ⟨349, true, (90491/200000)⟩⟩, ⟨.polynomial 68, [93, 92, 39], ⟨137, true, (317969/1000000)⟩⟩, ⟨.polynomial 69, [94, 31, 84], ⟨138, true, (78173/250000)⟩⟩, ⟨.polynomial 70, [95, 93, 39], ⟨139, true, (349101/1000000)⟩⟩]
def state47 : List Endpoint := [⟨139, true, (349101/1000000)⟩, ⟨138, true, (78173/250000)⟩, ⟨137, true, (317969/1000000)⟩, ⟨349, true, (90491/200000)⟩, ⟨245, true, (389303/1000000)⟩, ⟨239, true, (6168/15625)⟩, ⟨237, true, (332441/1000000)⟩, ⟨78, false, (297527/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [32, 93, 84], ⟨389, true, (83639/200000)⟩⟩, ⟨.polynomial 72, [31, 91, 90], ⟨145, true, (154821/500000)⟩⟩, ⟨.polynomial 73, [40, 31, 87], ⟨469, true, (353741/1000000)⟩⟩, ⟨.polynomial 108, [46, 90, 88], ⟨569, true, (36647/125000)⟩⟩, ⟨.polynomial 109, [62, 21, 88], ⟨189, true, (368923/1000000)⟩⟩, ⟨.polynomial 5, [112, 19, 72, 105, 81], ⟨28, true, (102221/1000000)⟩⟩, ⟨.polynomial 6, [18, 70, 112, 21, 81], ⟨29, true, (59371/500000)⟩⟩, ⟨.polynomial 75, [107, 22, 12, 73, 80], ⟨234, true, (150041/1000000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (150041/1000000)⟩, ⟨29, true, (59371/500000)⟩, ⟨28, true, (102221/1000000)⟩, ⟨189, true, (368923/1000000)⟩, ⟨569, true, (36647/125000)⟩, ⟨469, true, (353741/1000000)⟩, ⟨145, true, (154821/500000)⟩, ⟨389, true, (83639/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 95, [91, 56, 57, 73, 21], ⟨34, false, (789171/1000000)⟩⟩, ⟨.polynomial 76, [74, 10, 106, 22, 57], ⟨358, true, (78647/500000)⟩⟩, ⟨.polynomial 119, [22, 101, 20, 14, 84], ⟨45, true, (31857/125000)⟩⟩, ⟨.polynomial 77, [3, 103, 15, 108, 56], ⟨248, true, (42719/250000)⟩⟩, ⟨.polynomial 78, [109, 103, 15, 104, 57], ⟨489, true, (43203/250000)⟩⟩, ⟨.polynomial 13, [118, 102, 116, 26, 93], ⟨357, true, (21783/125000)⟩⟩, ⟨.polynomial 79, [27, 106, 4, 12, 84], ⟨345, true, (4323/31250)⟩⟩, ⟨.polynomial 96, [5, 106, 67, 107, 60], ⟨589, true, (40987/250000)⟩⟩]
def state49 : List Endpoint := [⟨589, true, (40987/250000)⟩, ⟨345, true, (4323/31250)⟩, ⟨357, true, (21783/125000)⟩, ⟨489, true, (43203/250000)⟩, ⟨248, true, (42719/250000)⟩, ⟨45, true, (31857/125000)⟩, ⟨358, true, (78647/500000)⟩, ⟨34, false, (789171/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 97, [65, 60, 25, 112, 62], ⟨16, true, (185253/1000000)⟩⟩, ⟨.polynomial 98, [66, 106, 26, 19, 63], ⟨17, true, (83753/500000)⟩⟩, ⟨.polynomial 111, [46, 68, 119, 79, 54], ⟨268, true, (126653/1000000)⟩⟩, ⟨.polynomial 120, [79, 69, 120, 15, 55], ⟨568, true, (9147/40000)⟩⟩, ⟨.polynomial 80, [31, 70, 121, 7, 97], ⟨468, true, (71621/500000)⟩⟩, ⟨.polynomial 99, [14, 16, 123, 35, 98], ⟨129, true, (25061/200000)⟩⟩, ⟨.polynomial 100, [81, 106, 38, 107, 76], ⟨79, true, (189417/1000000)⟩⟩, ⟨.polynomial 81, [38, 107, 41, 10, 96], ⟨479, true, (107463/1000000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (107463/1000000)⟩, ⟨79, true, (189417/1000000)⟩, ⟨129, true, (25061/200000)⟩, ⟨468, true, (71621/500000)⟩, ⟨568, true, (9147/40000)⟩, ⟨268, true, (126653/1000000)⟩, ⟨17, true, (83753/500000)⟩, ⟨16, true, (185253/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨479, true, (107463/1000000)⟩, ⟨79, true, (189417/1000000)⟩, ⟨129, true, (25061/200000)⟩, ⟨468, true, (71621/500000)⟩, ⟨568, true, (9147/40000)⟩, ⟨268, true, (126653/1000000)⟩, ⟨17, true, (83753/500000)⟩, ⟨16, true, (185253/1000000)⟩, ⟨589, true, (40987/250000)⟩, ⟨345, true, (4323/31250)⟩, ⟨357, true, (21783/125000)⟩, ⟨489, true, (43203/250000)⟩, ⟨248, true, (42719/250000)⟩, ⟨45, true, (31857/125000)⟩, ⟨358, true, (78647/500000)⟩, ⟨34, false, (789171/1000000)⟩, ⟨234, true, (150041/1000000)⟩, ⟨28, true, (102221/1000000)⟩, ⟨189, true, (368923/1000000)⟩, ⟨469, true, (353741/1000000)⟩, ⟨145, true, (154821/500000)⟩, ⟨389, true, (83639/200000)⟩, ⟨139, true, (349101/1000000)⟩, ⟨137, true, (317969/1000000)⟩, ⟨245, true, (389303/1000000)⟩, ⟨239, true, (6168/15625)⟩, ⟨237, true, (332441/1000000)⟩, ⟨78, false, (297527/500000)⟩, ⟨58, true, (539037/1000000)⟩, ⟨15, true, (175933/500000)⟩, ⟨49, true, (250123/500000)⟩, ⟨24, true, (7697/25000)⟩, ⟨135, true, (353513/500000)⟩, ⟨289, true, (28397/40000)⟩, ⟨249, true, (28397/40000)⟩, ⟨89, true, (744133/1000000)⟩, ⟨47, false, (225971/500000)⟩, ⟨137, false, (553443/1000000)⟩, ⟨37, true, (95543/250000)⟩, ⟨146, false, (446049/1000000)⟩, ⟨26, true, (3047/25000)⟩, ⟨457, true, (61821/500000)⟩, ⟨456, true, (203303/1000000)⟩, ⟨368, true, (31673/250000)⟩, ⟨69, false, (448729/1000000)⟩, ⟨236, true, (64683/500000)⟩, ⟨467, true, (156261/1000000)⟩, ⟨247, true, (384217/1000000)⟩, ⟨169, true, (163101/1000000)⟩, ⟨267, true, (4403/40000)⟩, ⟨345, false, (14677/50000)⟩, ⟨135, false, (215599/250000)⟩, ⟨134, false, (27663/40000)⟩, ⟨13, true, (350263/1000000)⟩, ⟨689, true, (167383/500000)⟩, ⟨134, true, (444873/1000000)⟩, ⟨689, false, (62881/125000)⟩, ⟨69, true, (280447/1000000)⟩, ⟨56, true, (56269/250000)⟩, ⟨269, true, (86193/500000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 44, 45, 47, 49, 52, 54, 55, 57, 60, 61, 62, 63, 64, 65, 69, 70, 72, 73, 74, 77, 78, 83, 84, 85, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 112, [59, 73, 33, 74, 56], ⟨279, true, (32623/200000)⟩⟩, ⟨.polynomial 121, [49, 74, 19, 75, 57], ⟨179, true, (24589/250000)⟩⟩, ⟨.polynomial 115, [75, 60, 56, 94, 76, 30, 70], ⟨678, true, (38711/250000)⟩⟩, ⟨.polynomial 82, [92, 60, 24, 43, 28, 93, 66], ⟨36, true, (129793/1000000)⟩⟩, ⟨.polynomial 26, [13, 10, 24, 42, 59, 96, 55], ⟨47, true, (106031/500000)⟩⟩, ⟨.polynomial 83, [54, 40, 79, 22, 4, 95, 32], ⟨269, true, (179121/1000000)⟩⟩, ⟨.polynomial 29, [38, 46, 35, 51, 59, 93, 78], ⟨126, true, (46853/250000)⟩⟩, ⟨.polynomial 84, [20, 92, 49, 60, 100, 39, 59], ⟨56, true, (58079/250000)⟩⟩]
def state51 : List Endpoint := [⟨56, true, (58079/250000)⟩, ⟨126, true, (46853/250000)⟩, ⟨269, true, (179121/1000000)⟩, ⟨47, true, (106031/500000)⟩, ⟨36, true, (129793/1000000)⟩, ⟨678, true, (38711/250000)⟩, ⟨179, true, (24589/250000)⟩, ⟨279, true, (32623/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 102, [101, 31, 54, 61, 3, 93, 60], ⟨67, true, (75209/500000)⟩⟩, ⟨.polynomial 85, [53, 61, 102, 31, 39, 94, 28], ⟨13, false, (653983/1000000)⟩⟩, ⟨.polynomial 85, [103, 32, 29, 63, 40, 95, 62], ⟨69, true, (4584/15625)⟩⟩, ⟨.polynomial 86, [23, 94, 22, 56, 45, 54, 74], ⟨346, true, (36563/250000)⟩⟩, ⟨.polynomial 122, [107, 31, 14, 105, 103, 100, 51], ⟨29, true, (11927/100000)⟩⟩, ⟨.polynomial 87, [45, 106, 42, 1, 66, 55, 85], ⟨146, true, (107487/500000)⟩⟩, ⟨.polynomial 123, [103, 33, 35, 102, 39, 17, 77], ⟨346, true, (73209/500000)⟩⟩, ⟨.polynomial 124, [110, 15, 106, 62, 2, 94, 51], ⟨129, true, (3143/25000)⟩⟩]
def state52 : List Endpoint := [⟨129, true, (3143/25000)⟩, ⟨346, true, (73209/500000)⟩, ⟨146, true, (107487/500000)⟩, ⟨29, true, (11927/100000)⟩, ⟨346, true, (36563/250000)⟩, ⟨69, true, (4584/15625)⟩, ⟨13, false, (653983/1000000)⟩, ⟨67, true, (75209/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 88, [97, 39, 30, 95, 102, 94, 66], ⟨178, true, (90019/500000)⟩⟩, ⟨.polynomial 90, [33, 90, 64, 38, 43, 28, 80], ⟨347, true, (264783/1000000)⟩⟩, ⟨.polynomial 38, [14, 111, 3], ⟨34, true, (369211/1000000)⟩⟩, ⟨.polynomial 39, [112, 109, 22], ⟨48, true, (164621/500000)⟩⟩, ⟨.polynomial 40, [112, 26, 98], ⟨15, true, (176753/500000)⟩⟩, ⟨.polynomial 103, [13, 111, 25], ⟨58, true, (553991/1000000)⟩⟩, ⟨.polynomial 104, [29, 112, 97], ⟨18, true, (371253/1000000)⟩⟩, ⟨.polynomial 91, [113, 12, 90], ⟨689, false, (490119/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, false, (490119/1000000)⟩, ⟨18, true, (371253/1000000)⟩, ⟨58, true, (553991/1000000)⟩, ⟨15, true, (176753/500000)⟩, ⟨48, true, (164621/500000)⟩, ⟨34, true, (369211/1000000)⟩, ⟨347, true, (264783/1000000)⟩, ⟨178, true, (90019/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨689, false, (490119/1000000)⟩, ⟨18, true, (371253/1000000)⟩, ⟨58, true, (553991/1000000)⟩, ⟨15, true, (176753/500000)⟩, ⟨48, true, (164621/500000)⟩, ⟨34, true, (369211/1000000)⟩, ⟨347, true, (264783/1000000)⟩, ⟨178, true, (90019/500000)⟩, ⟨129, true, (3143/25000)⟩, ⟨346, true, (73209/500000)⟩, ⟨146, true, (107487/500000)⟩, ⟨29, true, (11927/100000)⟩, ⟨69, true, (4584/15625)⟩, ⟨13, false, (653983/1000000)⟩, ⟨67, true, (75209/500000)⟩, ⟨56, true, (58079/250000)⟩, ⟨126, true, (46853/250000)⟩, ⟨269, true, (179121/1000000)⟩, ⟨47, true, (106031/500000)⟩, ⟨36, true, (129793/1000000)⟩, ⟨678, true, (38711/250000)⟩, ⟨179, true, (24589/250000)⟩, ⟨279, true, (32623/200000)⟩, ⟨479, true, (107463/1000000)⟩, ⟨79, true, (189417/1000000)⟩, ⟨568, true, (9147/40000)⟩, ⟨268, true, (126653/1000000)⟩, ⟨17, true, (83753/500000)⟩, ⟨589, true, (40987/250000)⟩, ⟨345, true, (4323/31250)⟩, ⟨357, true, (21783/125000)⟩, ⟨489, true, (43203/250000)⟩, ⟨248, true, (42719/250000)⟩, ⟨34, false, (789171/1000000)⟩, ⟨145, true, (154821/500000)⟩, ⟨389, true, (83639/200000)⟩, ⟨137, true, (317969/1000000)⟩, ⟨245, true, (389303/1000000)⟩, ⟨237, true, (332441/1000000)⟩, ⟨24, true, (7697/25000)⟩, ⟨135, true, (353513/500000)⟩, ⟨289, true, (28397/40000)⟩, ⟨249, true, (28397/40000)⟩, ⟨89, true, (744133/1000000)⟩, ⟨137, false, (553443/1000000)⟩, ⟨26, true, (3047/25000)⟩, ⟨457, true, (61821/500000)⟩, ⟨456, true, (203303/1000000)⟩, ⟨467, true, (156261/1000000)⟩, ⟨267, true, (4403/40000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 39, 44, 45, 47, 48, 50, 55, 56, 57, 58, 59, 61, 64, 65, 66, 70, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [24, 57, 63], ⟨78, false, (297039/500000)⟩⟩, ⟨.polynomial 45, [50, 27, 21], ⟨278, true, (97893/250000)⟩⟩, ⟨.polynomial 46, [24, 55, 65], ⟨278, false, (31019/50000)⟩⟩, ⟨.polynomial 117, [12, 78, 13], ⟨134, true, (56799/125000)⟩⟩, ⟨.polynomial 94, [52, 27, 68], ⟨469, true, (89181/250000)⟩⟩, ⟨.polynomial 49, [12, 26, 68], ⟨189, true, (185697/500000)⟩⟩, ⟨.polynomial 50, [26, 70, 69], ⟨689, true, (85211/250000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (176753/500000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (176753/500000)⟩, ⟨689, true, (85211/250000)⟩, ⟨189, true, (185697/500000)⟩, ⟨469, true, (89181/250000)⟩, ⟨134, true, (56799/125000)⟩, ⟨278, false, (31019/50000)⟩, ⟨278, true, (97893/250000)⟩, ⟨78, false, (297039/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [21], ⟨15, false, (653983/1000000)⟩⟩, ⟨.polynomial 53, [43], ⟨134, false, (345179/500000)⟩⟩, ⟨.polynomial 53, [6], ⟨145, false, (68201/125000)⟩⟩, ⟨.polynomial 54, [40], ⟨135, false, (26927/31250)⟩⟩, ⟨.polynomial 54, [52], ⟨345, false, (146487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 22, 96, 32, 16, 53, 47], ⟨156, true, (36461/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 23, 97, 33, 96, 44, 60], ⟨567, true, (3363/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 24, 98, 34, 42, 51, 84], ⟨167, true, (66667/500000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (66667/500000)⟩, ⟨567, true, (3363/31250)⟩, ⟨156, true, (36461/100000)⟩, ⟨345, false, (146487/500000)⟩, ⟨135, false, (26927/31250)⟩, ⟨145, false, (68201/125000)⟩, ⟨134, false, (345179/500000)⟩, ⟨15, false, (653983/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [7, 84, 43, 98, 61, 93, 32], ⟨267, true, (27633/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [8, 85, 44, 99, 101, 57], ⟨357, true, (35173/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 43, 98, 33, 99, 85, 12], ⟨169, true, (41697/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 85, 43, 101, 58, 56, 61], ⟨247, true, (387901/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [78, 86, 44, 102, 103, 67, 15], ⟨467, true, (80909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [20, 41, 101, 35, 107, 59, 100], ⟨236, true, (130483/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [79, 15, 34, 102, 79], ⟨69, false, (442651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [80, 16, 35, 103, 27, 54], ⟨468, true, (146369/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (146369/1000000)⟩, ⟨69, false, (442651/1000000)⟩, ⟨236, true, (130483/1000000)⟩, ⟨467, true, (80909/500000)⟩, ⟨247, true, (387901/1000000)⟩, ⟨169, true, (41697/250000)⟩, ⟨357, true, (35173/200000)⟩, ⟨267, true, (27633/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [81, 17, 36, 104, 26, 52], ⟨568, true, (232827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 20, 42, 103, 104, 101, 60], ⟨368, true, (7969/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 49, 48, 6, 105, 102, 61], ⟨378, true, (118459/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [24, 47, 53, 10, 24], ⟨268, false, (88751/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 21, 45, 54, 65, 99, 98], ⟨456, true, (208223/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 92, 51, 27, 66, 100, 99], ⟨457, true, (124439/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [83, 93, 52, 28, 72, 61], ⟨479, true, (53743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [21, 41, 106, 40, 117, 70, 116], ⟨26, true, (121947/1000000)⟩⟩]
def state57 : List Endpoint := [⟨26, true, (121947/1000000)⟩, ⟨479, true, (53743/500000)⟩, ⟨457, true, (124439/1000000)⟩, ⟨456, true, (208223/1000000)⟩, ⟨268, false, (88751/250000)⟩, ⟨378, true, (118459/500000)⟩, ⟨368, true, (7969/62500)⟩, ⟨568, true, (232827/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨26, true, (121947/1000000)⟩, ⟨479, true, (53743/500000)⟩, ⟨457, true, (124439/1000000)⟩, ⟨456, true, (208223/1000000)⟩, ⟨268, false, (88751/250000)⟩, ⟨378, true, (118459/500000)⟩, ⟨368, true, (7969/62500)⟩, ⟨568, true, (232827/1000000)⟩, ⟨468, true, (146369/1000000)⟩, ⟨69, false, (442651/1000000)⟩, ⟨236, true, (130483/1000000)⟩, ⟨467, true, (80909/500000)⟩, ⟨247, true, (387901/1000000)⟩, ⟨169, true, (41697/250000)⟩, ⟨357, true, (35173/200000)⟩, ⟨267, true, (27633/250000)⟩, ⟨167, true, (66667/500000)⟩, ⟨567, true, (3363/31250)⟩, ⟨156, true, (36461/100000)⟩, ⟨345, false, (146487/500000)⟩, ⟨135, false, (26927/31250)⟩, ⟨145, false, (68201/125000)⟩, ⟨134, false, (345179/500000)⟩, ⟨15, false, (653983/1000000)⟩, ⟨13, true, (176753/500000)⟩, ⟨689, true, (85211/250000)⟩, ⟨189, true, (185697/500000)⟩, ⟨134, true, (56799/125000)⟩, ⟨689, false, (490119/1000000)⟩, ⟨18, true, (371253/1000000)⟩, ⟨15, true, (176753/500000)⟩, ⟨48, true, (164621/500000)⟩, ⟨34, true, (369211/1000000)⟩, ⟨347, true, (264783/1000000)⟩, ⟨178, true, (90019/500000)⟩, ⟨129, true, (3143/25000)⟩, ⟨29, true, (11927/100000)⟩, ⟨69, true, (4584/15625)⟩, ⟨67, true, (75209/500000)⟩, ⟨56, true, (58079/250000)⟩, ⟨269, true, (179121/1000000)⟩, ⟨47, true, (106031/500000)⟩, ⟨678, true, (38711/250000)⟩, ⟨179, true, (24589/250000)⟩, ⟨345, true, (4323/31250)⟩, ⟨248, true, (42719/250000)⟩, ⟨137, true, (317969/1000000)⟩, ⟨289, true, (28397/40000)⟩, ⟨89, true, (744133/1000000)⟩, ⟨137, false, (553443/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨139, false, (171934635699491/251000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 33, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 49, 50, 52, 53, 61, 64, 68, 73, 75, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 66, 46, 14, 24, 30], ⟨17, true, (42151/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [50, 17, 73, 74, 23, 68], ⟨146, false, (442717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 68, 69, 4, 34, 84, 26], ⟨37, true, (38621/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 46, 4, 70, 34, 32, 51], ⟨78, true, (205473/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [55, 47, 5, 71, 26, 56], ⟨137, false, (548747/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [33, 67, 68, 47, 86, 36, 64], ⟨47, false, (440593/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [34, 68, 69, 48, 43, 54], ⟨79, true, (196867/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [35, 69, 70, 49, 11, 60], ⟨278, false, (611227/1000000)⟩⟩]
def state58 : List Endpoint := [⟨278, false, (611227/1000000)⟩, ⟨79, true, (196867/1000000)⟩, ⟨47, false, (440593/1000000)⟩, ⟨137, false, (548747/1000000)⟩, ⟨78, true, (205473/500000)⟩, ⟨37, true, (38621/100000)⟩, ⟨146, false, (442717/1000000)⟩, ⟨17, true, (42151/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [36, 70, 71, 50, 48, 55], ⟨279, true, (21087/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [37, 71, 72, 51, 22, 35], ⟨179, true, (102119/1000000)⟩⟩, ⟨.polynomial 55, [48, 73], ⟨89, true, (187567/250000)⟩⟩, ⟨.polynomial 56, [26, 74], ⟨249, true, (355191/500000)⟩⟩, ⟨.polynomial 57, [27, 75], ⟨289, true, (355191/500000)⟩⟩, ⟨.polynomial 58, [85, 30], ⟨135, true, (353733/500000)⟩⟩, ⟨.polynomial 59, [14, 95, 90], ⟨24, true, (307947/1000000)⟩⟩, ⟨.polynomial 61, [96, 93, 23], ⟨48, true, (332369/1000000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (332369/1000000)⟩, ⟨24, true, (307947/1000000)⟩, ⟨135, true, (353733/500000)⟩, ⟨289, true, (355191/500000)⟩, ⟨249, true, (355191/500000)⟩, ⟨89, true, (187567/250000)⟩, ⟨179, true, (102119/1000000)⟩, ⟨279, true, (21087/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [57, 9, 17], ⟨49, true, (103283/200000)⟩⟩, ⟨.polynomial 63, [97, 16, 83], ⟨15, true, (88651/250000)⟩⟩, ⟨.polynomial 105, [57, 96, 25], ⟨58, true, (558143/1000000)⟩⟩, ⟨.polynomial 106, [99, 12, 84], ⟨59, true, (382867/1000000)⟩⟩, ⟨.polynomial 107, [77, 13, 82], ⟨78, false, (146657/250000)⟩⟩, ⟨.polynomial 65, [31, 36, 93], ⟨237, true, (66803/200000)⟩⟩, ⟨.polynomial 66, [32, 62, 93], ⟨239, true, (100651/250000)⟩⟩, ⟨.polynomial 67, [99, 98, 26], ⟨245, true, (394223/1000000)⟩⟩]
def state60 : List Endpoint := [⟨245, true, (394223/1000000)⟩, ⟨239, true, (100651/250000)⟩, ⟨237, true, (66803/200000)⟩, ⟨78, false, (146657/250000)⟩, ⟨59, true, (382867/1000000)⟩, ⟨58, true, (558143/1000000)⟩, ⟨15, true, (88651/250000)⟩, ⟨49, true, (103283/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 1, [57, 94, 25], ⟨349, true, (465269/1000000)⟩⟩, ⟨.polynomial 68, [98, 97, 41], ⟨137, true, (159667/500000)⟩⟩, ⟨.polynomial 69, [99, 32, 90], ⟨138, true, (9797/31250)⟩⟩, ⟨.polynomial 70, [100, 98, 40], ⟨139, true, (88197/250000)⟩⟩, ⟨.polynomial 71, [33, 98, 90], ⟨389, true, (211459/500000)⟩⟩, ⟨.polynomial 72, [31, 96, 95], ⟨145, true, (310439/1000000)⟩⟩, ⟨.polynomial 73, [41, 31, 93], ⟨469, true, (5661/15625)⟩⟩, ⟨.polynomial 108, [48, 96, 94], ⟨569, true, (18351/62500)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (18351/62500)⟩, ⟨469, true, (5661/15625)⟩, ⟨145, true, (310439/1000000)⟩, ⟨389, true, (211459/500000)⟩, ⟨139, true, (88197/250000)⟩, ⟨138, true, (9797/31250)⟩, ⟨137, true, (159667/500000)⟩, ⟨349, true, (465269/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 109, [66, 22, 94], ⟨189, true, (375157/1000000)⟩⟩, ⟨.polynomial 5, [117, 20, 69, 110, 89], ⟨28, true, (25617/250000)⟩⟩, ⟨.polynomial 6, [19, 69, 117, 22, 89], ⟨29, true, (23909/200000)⟩⟩, ⟨.polynomial 75, [112, 23, 12, 80, 88], ⟨234, true, (19233/125000)⟩⟩, ⟨.polynomial 95, [97, 58, 60, 80, 22], ⟨34, false, (31447/40000)⟩⟩, ⟨.polynomial 76, [81, 10, 111, 23, 59], ⟨358, true, (253/1600)⟩⟩, ⟨.polynomial 119, [23, 106, 21, 14, 92], ⟨45, true, (264943/1000000)⟩⟩, ⟨.polynomial 77, [3, 108, 15, 113, 58], ⟨248, true, (173981/1000000)⟩⟩]
def state62 : List Endpoint := [⟨248, true, (173981/1000000)⟩, ⟨45, true, (264943/1000000)⟩, ⟨358, true, (253/1600)⟩, ⟨34, false, (31447/40000)⟩, ⟨234, true, (19233/125000)⟩, ⟨29, true, (23909/200000)⟩, ⟨28, true, (25617/250000)⟩, ⟨189, true, (375157/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨248, true, (173981/1000000)⟩, ⟨45, true, (264943/1000000)⟩, ⟨358, true, (253/1600)⟩, ⟨34, false, (31447/40000)⟩, ⟨234, true, (19233/125000)⟩, ⟨29, true, (23909/200000)⟩, ⟨28, true, (25617/250000)⟩, ⟨189, true, (375157/1000000)⟩, ⟨569, true, (18351/62500)⟩, ⟨469, true, (5661/15625)⟩, ⟨145, true, (310439/1000000)⟩, ⟨389, true, (211459/500000)⟩, ⟨139, true, (88197/250000)⟩, ⟨137, true, (159667/500000)⟩, ⟨349, true, (465269/1000000)⟩, ⟨245, true, (394223/1000000)⟩, ⟨239, true, (100651/250000)⟩, ⟨237, true, (66803/200000)⟩, ⟨78, false, (146657/250000)⟩, ⟨59, true, (382867/1000000)⟩, ⟨58, true, (558143/1000000)⟩, ⟨15, true, (88651/250000)⟩, ⟨49, true, (103283/200000)⟩, ⟨48, true, (332369/1000000)⟩, ⟨24, true, (307947/1000000)⟩, ⟨135, true, (353733/500000)⟩, ⟨289, true, (355191/500000)⟩, ⟨249, true, (355191/500000)⟩, ⟨89, true, (187567/250000)⟩, ⟨279, true, (21087/125000)⟩, ⟨278, false, (611227/1000000)⟩, ⟨47, false, (440593/1000000)⟩, ⟨137, false, (548747/1000000)⟩, ⟨78, true, (205473/500000)⟩, ⟨37, true, (38621/100000)⟩, ⟨146, false, (442717/1000000)⟩, ⟨26, true, (121947/1000000)⟩, ⟨457, true, (124439/1000000)⟩, ⟨456, true, (208223/1000000)⟩, ⟨368, true, (7969/62500)⟩, ⟨69, false, (442651/1000000)⟩, ⟨236, true, (130483/1000000)⟩, ⟨467, true, (80909/500000)⟩, ⟨247, true, (387901/1000000)⟩, ⟨169, true, (41697/250000)⟩, ⟨267, true, (27633/250000)⟩, ⟨156, true, (36461/100000)⟩, ⟨345, false, (146487/500000)⟩, ⟨135, false, (26927/31250)⟩, ⟨134, false, (345179/500000)⟩, ⟨15, false, (653983/1000000)⟩, ⟨13, true, (176753/500000)⟩, ⟨689, true, (85211/250000)⟩, ⟨134, true, (56799/125000)⟩, ⟨689, false, (490119/1000000)⟩, ⟨347, true, (264783/1000000)⟩, ⟨69, true, (4584/15625)⟩, ⟨56, true, (58079/250000)⟩, ⟨269, true, (179121/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 40, 42, 43, 46, 49, 50, 51, 52, 53, 55, 58, 59, 60, 62, 63, 64, 65, 67, 68, 73, 77, 79, 80, 90, 91, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 78, [80, 74, 14, 75, 47], ⟨489, true, (177213/1000000)⟩⟩, ⟨.polynomial 13, [89, 73, 87, 26, 51], ⟨357, true, (175927/1000000)⟩⟩, ⟨.polynomial 79, [27, 77, 4, 12, 61], ⟨345, true, (4339/31250)⟩⟩, ⟨.polynomial 97, [54, 49, 24, 82, 51], ⟨16, true, (187857/1000000)⟩⟩, ⟨.polynomial 98, [55, 76, 25, 17, 52], ⟨17, true, (16957/100000)⟩⟩, ⟨.polynomial 111, [41, 57, 89, 63, 45], ⟨268, true, (32883/250000)⟩⟩, ⟨.polynomial 120, [63, 58, 90, 14, 46], ⟨568, true, (60143/250000)⟩⟩, ⟨.polynomial 18, [13, 18, 35, 90, 68], ⟨38, true, (16131/125000)⟩⟩]
def state63 : List Endpoint := [⟨38, true, (16131/125000)⟩, ⟨568, true, (60143/250000)⟩, ⟨268, true, (32883/250000)⟩, ⟨17, true, (16957/100000)⟩, ⟨16, true, (187857/1000000)⟩, ⟨345, true, (4339/31250)⟩, ⟨357, true, (175927/1000000)⟩, ⟨489, true, (177213/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 80, [31, 60, 92, 7, 71], ⟨468, true, (37013/250000)⟩⟩, ⟨.polynomial 99, [14, 16, 94, 35, 72], ⟨129, true, (63271/500000)⟩⟩, ⟨.polynomial 100, [66, 78, 38, 79, 64], ⟨79, true, (198031/1000000)⟩⟩, ⟨.polynomial 81, [38, 79, 40, 10, 72], ⟨479, true, (54741/500000)⟩⟩, ⟨.polynomial 112, [70, 80, 38, 81, 66], ⟨279, true, (168783/1000000)⟩⟩, ⟨.polynomial 121, [57, 81, 20, 82, 67], ⟨179, true, (102833/1000000)⟩⟩, ⟨.polynomial 114, [93, 33, 91, 35, 26, 71, 81], ⟨169, true, (34351/200000)⟩⟩, ⟨.polynomial 115, [83, 72, 67, 101, 84, 35, 79], ⟨678, true, (159413/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (159413/1000000)⟩, ⟨169, true, (34351/200000)⟩, ⟨179, true, (102833/1000000)⟩, ⟨279, true, (168783/1000000)⟩, ⟨479, true, (54741/500000)⟩, ⟨79, true, (198031/1000000)⟩, ⟨129, true, (63271/500000)⟩, ⟨468, true, (37013/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 82, [99, 72, 27, 52, 32, 100, 77], ⟨36, true, (132687/1000000)⟩⟩, ⟨.polynomial 26, [14, 12, 27, 51, 70, 103, 65], ⟨47, true, (21551/100000)⟩⟩, ⟨.polynomial 125, [93, 7, 17, 104, 92, 51, 49], ⟨589, true, (41487/250000)⟩⟩, ⟨.polynomial 83, [64, 47, 88, 25, 6, 103, 37], ⟨269, true, (184367/1000000)⟩⟩, ⟨.polynomial 29, [45, 56, 41, 61, 71, 101, 87], ⟨126, true, (23591/125000)⟩⟩, ⟨.polynomial 84, [22, 100, 59, 72, 108, 46, 70], ⟨56, true, (118809/500000)⟩⟩, ⟨.polynomial 102, [109, 35, 64, 73, 4, 101, 71], ⟨67, true, (154911/1000000)⟩⟩, ⟨.polynomial 85, [63, 72, 110, 35, 45, 102, 32], ⟨13, false, (620341/1000000)⟩⟩]
def state65 : List Endpoint := [⟨13, false, (620341/1000000)⟩, ⟨67, true, (154911/1000000)⟩, ⟨56, true, (118809/500000)⟩, ⟨126, true, (23591/125000)⟩, ⟨269, true, (184367/1000000)⟩, ⟨589, true, (41487/250000)⟩, ⟨47, true, (21551/100000)⟩, ⟨36, true, (132687/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 85, [111, 36, 33, 75, 46, 103, 73], ⟨69, true, (151307/500000)⟩⟩, ⟨.polynomial 85, [112, 37, 34, 76, 47, 104, 65], ⟨134, true, (471957/1000000)⟩⟩, ⟨.polynomial 86, [26, 103, 25, 67, 53, 65, 87], ⟨346, true, (148181/1000000)⟩⟩, ⟨.polynomial 122, [116, 36, 17, 114, 112, 109, 62], ⟨29, true, (61113/500000)⟩⟩, ⟨.polynomial 87, [53, 115, 49, 1, 79, 66, 95], ⟨146, true, (43799/200000)⟩⟩, ⟨.polynomial 123, [112, 38, 40, 111, 45, 20, 90], ⟨346, true, (151321/1000000)⟩⟩, ⟨.polynomial 124, [119, 18, 115, 73, 2, 103, 61], ⟨129, true, (65393/500000)⟩⟩, ⟨.polynomial 126, [119, 104, 52, 86, 82, 68, 79], ⟨47, true, (217187/1000000)⟩⟩]
def state66 : List Endpoint := [⟨47, true, (217187/1000000)⟩, ⟨129, true, (65393/500000)⟩, ⟨346, true, (151321/1000000)⟩, ⟨146, true, (43799/200000)⟩, ⟨29, true, (61113/500000)⟩, ⟨346, true, (148181/1000000)⟩, ⟨134, true, (471957/1000000)⟩, ⟨69, true, (151307/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨47, true, (217187/1000000)⟩, ⟨129, true, (65393/500000)⟩, ⟨346, true, (151321/1000000)⟩, ⟨146, true, (43799/200000)⟩, ⟨29, true, (61113/500000)⟩, ⟨134, true, (471957/1000000)⟩, ⟨69, true, (151307/500000)⟩, ⟨13, false, (620341/1000000)⟩, ⟨67, true, (154911/1000000)⟩, ⟨56, true, (118809/500000)⟩, ⟨126, true, (23591/125000)⟩, ⟨269, true, (184367/1000000)⟩, ⟨589, true, (41487/250000)⟩, ⟨36, true, (132687/1000000)⟩, ⟨678, true, (159413/1000000)⟩, ⟨169, true, (34351/200000)⟩, ⟨179, true, (102833/1000000)⟩, ⟨279, true, (168783/1000000)⟩, ⟨479, true, (54741/500000)⟩, ⟨79, true, (198031/1000000)⟩, ⟨468, true, (37013/250000)⟩, ⟨38, true, (16131/125000)⟩, ⟨568, true, (60143/250000)⟩, ⟨268, true, (32883/250000)⟩, ⟨17, true, (16957/100000)⟩, ⟨16, true, (187857/1000000)⟩, ⟨345, true, (4339/31250)⟩, ⟨357, true, (175927/1000000)⟩, ⟨489, true, (177213/1000000)⟩, ⟨248, true, (173981/1000000)⟩, ⟨358, true, (253/1600)⟩, ⟨34, false, (31447/40000)⟩, ⟨234, true, (19233/125000)⟩, ⟨145, true, (310439/1000000)⟩, ⟨389, true, (211459/500000)⟩, ⟨137, true, (159667/500000)⟩, ⟨245, true, (394223/1000000)⟩, ⟨237, true, (66803/200000)⟩, ⟨24, true, (307947/1000000)⟩, ⟨135, true, (353733/500000)⟩, ⟨289, true, (355191/500000)⟩, ⟨249, true, (355191/500000)⟩, ⟨89, true, (187567/250000)⟩, ⟨278, false, (611227/1000000)⟩, ⟨137, false, (548747/1000000)⟩, ⟨26, true, (121947/1000000)⟩, ⟨457, true, (124439/1000000)⟩, ⟨456, true, (208223/1000000)⟩, ⟨467, true, (80909/500000)⟩, ⟨247, true, (387901/1000000)⟩, ⟨267, true, (27633/250000)⟩, ⟨345, false, (146487/500000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 42, 43, 45, 47, 49, 56, 57, 58, 59, 60, 62, 64, 68, 69, 70, 74, 75, 77, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 88, [68, 35, 30, 66, 73, 65, 51], ⟨178, true, (181083/1000000)⟩⟩, ⟨.polynomial 90, [33, 62, 50, 35, 38, 29, 55], ⟨347, true, (16939/62500)⟩⟩, ⟨.polynomial 38, [15, 82, 4], ⟨34, true, (23563/62500)⟩⟩, ⟨.polynomial 127, [16, 9, 73], ⟨39, true, (528301/1000000)⟩⟩, ⟨.polynomial 39, [84, 81, 24], ⟨48, true, (83513/250000)⟩⟩, ⟨.polynomial 40, [84, 29, 70], ⟨15, true, (35557/100000)⟩⟩, ⟨.polynomial 103, [15, 83, 28], ⟨58, true, (57119/100000)⟩⟩, ⟨.polynomial 104, [32, 84, 70], ⟨18, true, (373857/1000000)⟩⟩]
def state67 : List Endpoint := [⟨18, true, (373857/1000000)⟩, ⟨58, true, (57119/100000)⟩, ⟨15, true, (35557/100000)⟩, ⟨48, true, (83513/250000)⟩, ⟨39, true, (528301/1000000)⟩, ⟨34, true, (23563/62500)⟩, ⟨347, true, (16939/62500)⟩, ⟨178, true, (181083/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [85, 14, 64], ⟨689, false, (480881/1000000)⟩⟩, ⟨.polynomial 42, [28, 65, 70], ⟨78, false, (73183/125000)⟩⟩, ⟨.polynomial 45, [60, 33, 24], ⟨278, true, (401477/1000000)⟩⟩, ⟨.polynomial 118, [83, 81, 26], ⟨139, true, (71551/200000)⟩⟩, ⟨.polynomial 94, [60, 30, 74], ⟨469, true, (3643/10000)⟩⟩, ⟨.polynomial 49, [12, 29, 74], ⟨189, true, (94229/250000)⟩⟩, ⟨.polynomial 50, [28, 76, 75], ⟨689, true, (345413/1000000)⟩⟩, ⟨.polynomial 52, [9], ⟨13, true, (35557/100000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (35557/100000)⟩, ⟨689, true, (345413/1000000)⟩, ⟨189, true, (94229/250000)⟩, ⟨469, true, (3643/10000)⟩, ⟨139, true, (71551/200000)⟩, ⟨278, true, (401477/1000000)⟩, ⟨78, false, (73183/125000)⟩, ⟨689, false, (480881/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 52, [23], ⟨15, false, (620341/1000000)⟩⟩, ⟨.polynomial 53, [50], ⟨134, false, (689561/1000000)⟩⟩, ⟨.polynomial 54, [44], ⟨135, false, (26911/31250)⟩⟩, ⟨.polynomial 54, [58], ⟨345, false, (146267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 22, 100, 33, 14, 59, 53], ⟨156, true, (366091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 23, 101, 34, 100, 48, 67], ⟨567, true, (21623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 24, 102, 35, 46, 57, 88], ⟨167, true, (8407/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [6, 88, 47, 102, 68, 97, 33], ⟨267, true, (11169/100000)⟩⟩]
def state69 : List Endpoint := [⟨267, true, (11169/100000)⟩, ⟨167, true, (8407/62500)⟩, ⟨567, true, (21623/200000)⟩, ⟨156, true, (366091/1000000)⟩, ⟨345, false, (146267/500000)⟩, ⟨135, false, (26911/31250)⟩, ⟨134, false, (689561/1000000)⟩, ⟨15, false, (620341/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [7, 89, 48, 103, 105, 63], ⟨357, true, (46367/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [82, 89, 44, 104, 63, 61, 66], ⟨247, true, (390541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [83, 90, 45, 105, 106, 73, 13], ⟨467, true, (82901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 41, 104, 35, 110, 64, 103], ⟨236, true, (32821/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [84, 13, 34, 105, 84], ⟨69, false, (219041/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [85, 14, 35, 106, 24, 57], ⟨468, true, (150447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [86, 15, 36, 107, 23, 42], ⟨568, true, (48541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 18, 42, 106, 107, 104, 65], ⟨368, true, (25601/200000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (25601/200000)⟩, ⟨568, true, (48541/200000)⟩, ⟨468, true, (150447/1000000)⟩, ⟨69, false, (219041/500000)⟩, ⟨236, true, (32821/250000)⟩, ⟨467, true, (82901/500000)⟩, ⟨247, true, (390541/1000000)⟩, ⟨357, true, (46367/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 50, 49, 6, 108, 105, 66], ⟨378, true, (120001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [76, 47, 56, 9, 76], ⟨268, false, (85031/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 19, 45, 57, 70, 102, 101], ⟨456, true, (211707/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [89, 96, 52, 24, 71, 103, 102], ⟨457, true, (124961/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [90, 97, 53, 25, 77, 64], ⟨479, true, (109499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 40, 109, 39, 120, 75, 119], ⟨26, true, (121989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 103, 73, 13, 22, 32], ⟨17, true, (42563/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [83, 16, 110, 111, 21, 105], ⟨146, false, (440071/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (440071/1000000)⟩, ⟨17, true, (42563/250000)⟩, ⟨26, true, (121989/1000000)⟩, ⟨479, true, (109499/1000000)⟩, ⟨457, true, (124961/1000000)⟩, ⟨456, true, (211707/1000000)⟩, ⟨268, false, (85031/250000)⟩, ⟨378, true, (120001/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨146, false, (440071/1000000)⟩, ⟨17, true, (42563/250000)⟩, ⟨26, true, (121989/1000000)⟩, ⟨479, true, (109499/1000000)⟩, ⟨457, true, (124961/1000000)⟩, ⟨456, true, (211707/1000000)⟩, ⟨268, false, (85031/250000)⟩, ⟨378, true, (120001/500000)⟩, ⟨368, true, (25601/200000)⟩, ⟨568, true, (48541/200000)⟩, ⟨468, true, (150447/1000000)⟩, ⟨69, false, (219041/500000)⟩, ⟨236, true, (32821/250000)⟩, ⟨467, true, (82901/500000)⟩, ⟨247, true, (390541/1000000)⟩, ⟨267, true, (11169/100000)⟩, ⟨167, true, (8407/62500)⟩, ⟨567, true, (21623/200000)⟩, ⟨156, true, (366091/1000000)⟩, ⟨345, false, (146267/500000)⟩, ⟨135, false, (26911/31250)⟩, ⟨134, false, (689561/1000000)⟩, ⟨15, false, (620341/1000000)⟩, ⟨13, true, (35557/100000)⟩, ⟨689, true, (345413/1000000)⟩, ⟨189, true, (94229/250000)⟩, ⟨139, true, (71551/200000)⟩, ⟨689, false, (480881/1000000)⟩, ⟨18, true, (373857/1000000)⟩, ⟨48, true, (83513/250000)⟩, ⟨39, true, (528301/1000000)⟩, ⟨34, true, (23563/62500)⟩, ⟨347, true, (16939/62500)⟩, ⟨178, true, (181083/1000000)⟩, ⟨47, true, (217187/1000000)⟩, ⟨129, true, (65393/500000)⟩, ⟨346, true, (151321/1000000)⟩, ⟨29, true, (61113/500000)⟩, ⟨134, true, (471957/1000000)⟩, ⟨69, true, (151307/500000)⟩, ⟨67, true, (154911/1000000)⟩, ⟨56, true, (118809/500000)⟩, ⟨269, true, (184367/1000000)⟩, ⟨678, true, (159413/1000000)⟩, ⟨169, true, (34351/200000)⟩, ⟨179, true, (102833/1000000)⟩, ⟨38, true, (16131/125000)⟩, ⟨345, true, (4339/31250)⟩, ⟨248, true, (173981/1000000)⟩, ⟨289, true, (355191/500000)⟩, ⟨89, true, (187567/250000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 51, 54, 55, 56, 61, 66, 69, 80, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 45, 3, 65, 31, 23, 30], ⟨37, true, (390201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [53, 46, 4, 66, 30, 29, 51], ⟨78, true, (103923/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [29, 62, 63, 45, 81, 31, 59], ⟨47, false, (86401/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [30, 63, 64, 46, 79, 14], ⟨67, false, (250651/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [31, 64, 65, 47, 43, 54], ⟨79, true, (101811/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [32, 65, 66, 48, 11, 58], ⟨278, false, (301627/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [33, 66, 67, 49, 48, 55], ⟨279, true, (2163/12500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [34, 67, 68, 50, 51, 32], ⟨179, true, (10611/100000)⟩⟩]
def state72 : List Endpoint := [⟨179, true, (10611/100000)⟩, ⟨279, true, (2163/12500)⟩, ⟨278, false, (301627/500000)⟩, ⟨79, true, (101811/500000)⟩, ⟨67, false, (250651/1000000)⟩, ⟨47, false, (86401/200000)⟩, ⟨78, true, (103923/250000)⟩, ⟨37, true, (390201/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [48, 69], ⟨89, true, (754761/1000000)⟩⟩, ⟨.polynomial 56, [24, 70], ⟨249, true, (35577/50000)⟩⟩, ⟨.polynomial 57, [25, 71], ⟨289, true, (35577/50000)⟩⟩, ⟨.polynomial 58, [81, 28], ⟨135, true, (141593/200000)⟩⟩, ⟨.polynomial 59, [14, 91, 86], ⟨24, true, (307989/1000000)⟩⟩, ⟨.polynomial 61, [92, 89, 23], ⟨48, true, (336447/1000000)⟩⟩, ⟨.polynomial 62, [48, 9, 17], ⟨49, true, (132577/250000)⟩⟩, ⟨.polynomial 63, [93, 16, 79], ⟨15, true, (89063/250000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (89063/250000)⟩, ⟨49, true, (132577/250000)⟩, ⟨48, true, (336447/1000000)⟩, ⟨24, true, (307989/1000000)⟩, ⟨135, true, (141593/200000)⟩, ⟨289, true, (35577/50000)⟩, ⟨249, true, (35577/50000)⟩, ⟨89, true, (754761/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 105, [57, 92, 25], ⟨58, true, (573323/1000000)⟩⟩, ⟨.polynomial 106, [95, 12, 80], ⟨59, true, (194811/500000)⟩⟩, ⟨.polynomial 107, [73, 13, 78], ⟨78, false, (579873/1000000)⟩⟩, ⟨.polynomial 65, [31, 34, 89], ⟨237, true, (167987/500000)⟩⟩, ⟨.polynomial 66, [32, 62, 89], ⟨239, true, (408651/1000000)⟩⟩, ⟨.polynomial 67, [95, 94, 26], ⟨245, true, (397707/1000000)⟩⟩, ⟨.polynomial 1, [54, 90, 25], ⟨349, true, (473523/1000000)⟩⟩, ⟨.polynomial 68, [94, 93, 39], ⟨137, true, (5008/15625)⟩⟩]
def state74 : List Endpoint := [⟨137, true, (5008/15625)⟩, ⟨349, true, (473523/1000000)⟩, ⟨245, true, (397707/1000000)⟩, ⟨239, true, (408651/1000000)⟩, ⟨237, true, (167987/500000)⟩, ⟨78, false, (579873/1000000)⟩, ⟨59, true, (194811/500000)⟩, ⟨58, true, (573323/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [95, 32, 86], ⟨138, true, (62801/200000)⟩⟩, ⟨.polynomial 71, [32, 93, 85], ⟨389, true, (213001/500000)⟩⟩, ⟨.polynomial 72, [30, 91, 90], ⟨145, true, (310961/1000000)⟩⟩, ⟨.polynomial 73, [40, 30, 88], ⟨469, true, (368301/1000000)⟩⟩, ⟨.polynomial 108, [45, 91, 89], ⟨569, true, (58823/200000)⟩⟩, ⟨.polynomial 109, [62, 21, 89], ⟨189, true, (380193/1000000)⟩⟩, ⟨.polynomial 128, [112, 21, 67, 76, 88], ⟨28, true, (20687/200000)⟩⟩, ⟨.polynomial 129, [11, 79, 106, 45, 25], ⟨234, true, (157103/1000000)⟩⟩]
def state75 : List Endpoint := [⟨234, true, (157103/1000000)⟩, ⟨28, true, (20687/200000)⟩, ⟨189, true, (380193/1000000)⟩, ⟨569, true, (58823/200000)⟩, ⟨469, true, (368301/1000000)⟩, ⟨145, true, (310961/1000000)⟩, ⟨389, true, (213001/500000)⟩, ⟨138, true, (62801/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 95, [91, 53, 55, 79, 20], ⟨34, false, (391987/500000)⟩⟩, ⟨.polynomial 76, [80, 8, 105, 21, 54], ⟨358, true, (158709/1000000)⟩⟩, ⟨.polynomial 119, [21, 100, 19, 12, 88], ⟨45, true, (34163/125000)⟩⟩, ⟨.polynomial 77, [3, 102, 13, 107, 54], ⟨248, true, (8819/50000)⟩⟩, ⟨.polynomial 78, [108, 102, 13, 103, 55], ⟨489, true, (22513/125000)⟩⟩, ⟨.polynomial 13, [117, 101, 115, 25, 59], ⟨357, true, (185543/1000000)⟩⟩, ⟨.polynomial 79, [26, 105, 4, 11, 89], ⟨345, true, (17403/125000)⟩⟩, ⟨.polynomial 97, [62, 57, 23, 110, 59], ⟨16, true, (2963/15625)⟩⟩]
def state76 : List Endpoint := [⟨16, true, (2963/15625)⟩, ⟨345, true, (17403/125000)⟩, ⟨357, true, (185543/1000000)⟩, ⟨489, true, (22513/125000)⟩, ⟨248, true, (8819/50000)⟩, ⟨45, true, (34163/125000)⟩, ⟨358, true, (158709/1000000)⟩, ⟨34, false, (391987/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 98, [63, 104, 24, 16, 60], ⟨17, true, (170993/1000000)⟩⟩, ⟨.polynomial 111, [43, 65, 117, 83, 52], ⟨268, true, (135323/1000000)⟩⟩, ⟨.polynomial 120, [83, 66, 118, 13, 53], ⟨568, true, (249791/1000000)⟩⟩, ⟨.polynomial 18, [12, 17, 34, 118, 96], ⟨38, true, (32589/250000)⟩⟩, ⟨.polynomial 80, [30, 68, 120, 7, 99], ⟨468, true, (75849/500000)⟩⟩, ⟨.polynomial 100, [84, 105, 36, 106, 72], ⟨79, true, (204491/1000000)⟩⟩, ⟨.polynomial 81, [36, 106, 39, 9, 99], ⟨479, true, (55527/500000)⟩⟩, ⟨.polynomial 112, [89, 107, 36, 108, 74], ⟨279, true, (173263/1000000)⟩⟩]
def state77 : List Endpoint := [⟨279, true, (173263/1000000)⟩, ⟨479, true, (55527/500000)⟩, ⟨79, true, (204491/1000000)⟩, ⟨468, true, (75849/500000)⟩, ⟨38, true, (32589/250000)⟩, ⟨568, true, (249791/1000000)⟩, ⟨268, true, (135323/1000000)⟩, ⟨17, true, (170993/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨279, true, (173263/1000000)⟩, ⟨479, true, (55527/500000)⟩, ⟨79, true, (204491/1000000)⟩, ⟨468, true, (75849/500000)⟩, ⟨38, true, (32589/250000)⟩, ⟨568, true, (249791/1000000)⟩, ⟨268, true, (135323/1000000)⟩, ⟨17, true, (170993/1000000)⟩, ⟨16, true, (2963/15625)⟩, ⟨345, true, (17403/125000)⟩, ⟨357, true, (185543/1000000)⟩, ⟨489, true, (22513/125000)⟩, ⟨248, true, (8819/50000)⟩, ⟨45, true, (34163/125000)⟩, ⟨358, true, (158709/1000000)⟩, ⟨34, false, (391987/500000)⟩, ⟨234, true, (157103/1000000)⟩, ⟨28, true, (20687/200000)⟩, ⟨189, true, (380193/1000000)⟩, ⟨469, true, (368301/1000000)⟩, ⟨145, true, (310961/1000000)⟩, ⟨389, true, (213001/500000)⟩, ⟨137, true, (5008/15625)⟩, ⟨245, true, (397707/1000000)⟩, ⟨239, true, (408651/1000000)⟩, ⟨237, true, (167987/500000)⟩, ⟨78, false, (579873/1000000)⟩, ⟨59, true, (194811/500000)⟩, ⟨58, true, (573323/1000000)⟩, ⟨15, true, (89063/250000)⟩, ⟨49, true, (132577/250000)⟩, ⟨24, true, (307989/1000000)⟩, ⟨135, true, (141593/200000)⟩, ⟨289, true, (35577/50000)⟩, ⟨249, true, (35577/50000)⟩, ⟨89, true, (754761/1000000)⟩, ⟨278, false, (301627/500000)⟩, ⟨67, false, (250651/1000000)⟩, ⟨47, false, (86401/200000)⟩, ⟨78, true, (103923/250000)⟩, ⟨37, true, (390201/1000000)⟩, ⟨146, false, (440071/1000000)⟩, ⟨26, true, (121989/1000000)⟩, ⟨457, true, (124961/1000000)⟩, ⟨456, true, (211707/1000000)⟩, ⟨69, false, (219041/500000)⟩, ⟨236, true, (32821/250000)⟩, ⟨467, true, (82901/500000)⟩, ⟨247, true, (390541/1000000)⟩, ⟨267, true, (11169/100000)⟩, ⟨345, false, (146267/500000)⟩, ⟨135, false, (26911/31250)⟩, ⟨134, false, (689561/1000000)⟩, ⟨13, true, (35557/100000)⟩, ⟨689, true, (345413/1000000)⟩, ⟨139, true, (71551/200000)⟩, ⟨689, false, (480881/1000000)⟩, ⟨347, true, (16939/62500)⟩, ⟨129, true, (65393/500000)⟩, ⟨346, true, (151321/1000000)⟩, ⟨134, true, (471957/1000000)⟩, ⟨69, true, (151307/500000)⟩, ⟨56, true, (118809/500000)⟩, ⟨169, true, (34351/200000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 48, 50, 52, 53, 59, 60, 61, 62, 63, 67, 68, 69, 71, 72, 74, 75, 80, 83, 84, 86, 87, 89, 92, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 121, [63, 73, 18, 74, 56], ⟨179, true, (13343/125000)⟩⟩, ⟨.polynomial 130, [85, 92, 84, 30, 23, 63, 73], ⟨167, true, (67279/500000)⟩⟩, ⟨.polynomial 114, [86, 29, 84, 31, 57, 64, 74], ⟨169, true, (2752/15625)⟩⟩, ⟨.polynomial 115, [76, 65, 57, 94, 77, 31, 72], ⟨678, true, (162943/1000000)⟩⟩, ⟨.polynomial 82, [92, 65, 25, 46, 28, 93, 70], ⟨36, true, (67379/500000)⟩⟩, ⟨.polynomial 26, [14, 12, 25, 45, 65, 96, 56], ⟨47, true, (109757/500000)⟩⟩, ⟨.polynomial 125, [86, 8, 17, 97, 85, 45, 44], ⟨589, true, (86141/500000)⟩⟩, ⟨.polynomial 83, [56, 42, 81, 24, 7, 96, 33], ⟨269, true, (23719/125000)⟩⟩]
def state78 : List Endpoint := [⟨269, true, (23719/125000)⟩, ⟨589, true, (86141/500000)⟩, ⟨47, true, (109757/500000)⟩, ⟨36, true, (67379/500000)⟩, ⟨678, true, (162943/1000000)⟩, ⟨169, true, (2752/15625)⟩, ⟨167, true, (67279/500000)⟩, ⟨179, true, (13343/125000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 29, [40, 50, 37, 54, 61, 94, 80], ⟨126, true, (189621/1000000)⟩⟩, ⟨.polynomial 84, [22, 93, 53, 62, 101, 41, 61], ⟨56, true, (60377/250000)⟩⟩, ⟨.polynomial 102, [102, 32, 57, 63, 4, 94, 62], ⟨67, true, (158327/1000000)⟩⟩, ⟨.polynomial 85, [56, 63, 103, 66, 41, 95, 30], ⟨13, false, (119193/200000)⟩⟩, ⟨.polynomial 85, [104, 67, 31, 65, 42, 96, 64], ⟨69, true, (77421/250000)⟩⟩, ⟨.polynomial 85, [105, 68, 32, 66, 43, 97, 58], ⟨134, true, (243729/500000)⟩⟩, ⟨.polynomial 122, [108, 33, 72, 106, 104, 101, 55], ⟨29, true, (1001/8000)⟩⟩, ⟨.polynomial 87, [47, 107, 44, 74, 68, 59, 87], ⟨146, true, (111253/500000)⟩⟩]
def state79 : List Endpoint := [⟨146, true, (111253/500000)⟩, ⟨29, true, (1001/8000)⟩, ⟨134, true, (243729/500000)⟩, ⟨69, true, (77421/250000)⟩, ⟨13, false, (119193/200000)⟩, ⟨67, true, (158327/1000000)⟩, ⟨56, true, (60377/250000)⟩, ⟨126, true, (189621/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 123, [104, 35, 37, 103, 40, 19, 82], ⟨346, true, (31001/200000)⟩⟩, ⟨.polynomial 124, [111, 18, 107, 65, 2, 95, 55], ⟨129, true, (134917/1000000)⟩⟩, ⟨.polynomial 126, [111, 96, 47, 75, 71, 61, 69], ⟨47, true, (110459/500000)⟩⟩, ⟨.polynomial 88, [99, 41, 33, 97, 104, 96, 69], ⟨178, true, (36383/200000)⟩⟩, ⟨.polynomial 131, [115, 18, 73, 69, 114, 103, 57], ⟨123, true, (242873/1000000)⟩⟩, ⟨.polynomial 90, [37, 94, 69, 42, 46, 32, 87], ⟨347, true, (861/3125)⟩⟩, ⟨.polynomial 38, [17, 114, 5], ⟨34, true, (382763/1000000)⟩⟩, ⟨.polynomial 127, [18, 10, 105], ⟨39, true, (268721/500000)⟩⟩]
def state80 : List Endpoint := [⟨39, true, (268721/500000)⟩, ⟨34, true, (382763/1000000)⟩, ⟨347, true, (861/3125)⟩, ⟨123, true, (242873/1000000)⟩, ⟨178, true, (36383/200000)⟩, ⟨47, true, (110459/500000)⟩, ⟨129, true, (134917/1000000)⟩, ⟨346, true, (31001/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨39, true, (268721/500000)⟩, ⟨34, true, (382763/1000000)⟩, ⟨347, true, (861/3125)⟩, ⟨123, true, (242873/1000000)⟩, ⟨178, true, (36383/200000)⟩, ⟨47, true, (110459/500000)⟩, ⟨129, true, (134917/1000000)⟩, ⟨346, true, (31001/200000)⟩, ⟨146, true, (111253/500000)⟩, ⟨29, true, (1001/8000)⟩, ⟨134, true, (243729/500000)⟩, ⟨69, true, (77421/250000)⟩, ⟨13, false, (119193/200000)⟩, ⟨67, true, (158327/1000000)⟩, ⟨56, true, (60377/250000)⟩, ⟨126, true, (189621/1000000)⟩, ⟨269, true, (23719/125000)⟩, ⟨589, true, (86141/500000)⟩, ⟨36, true, (67379/500000)⟩, ⟨678, true, (162943/1000000)⟩, ⟨169, true, (2752/15625)⟩, ⟨167, true, (67279/500000)⟩, ⟨179, true, (13343/125000)⟩, ⟨279, true, (173263/1000000)⟩, ⟨479, true, (55527/500000)⟩, ⟨79, true, (204491/1000000)⟩, ⟨468, true, (75849/500000)⟩, ⟨38, true, (32589/250000)⟩, ⟨568, true, (249791/1000000)⟩, ⟨268, true, (135323/1000000)⟩, ⟨17, true, (170993/1000000)⟩, ⟨16, true, (2963/15625)⟩, ⟨345, true, (17403/125000)⟩, ⟨357, true, (185543/1000000)⟩, ⟨489, true, (22513/125000)⟩, ⟨248, true, (8819/50000)⟩, ⟨34, false, (391987/500000)⟩, ⟨145, true, (310961/1000000)⟩, ⟨389, true, (213001/500000)⟩, ⟨245, true, (397707/1000000)⟩, ⟨237, true, (167987/500000)⟩, ⟨24, true, (307989/1000000)⟩, ⟨135, true, (141593/200000)⟩, ⟨289, true, (35577/50000)⟩, ⟨249, true, (35577/50000)⟩, ⟨89, true, (754761/1000000)⟩, ⟨278, false, (301627/500000)⟩, ⟨26, true, (121989/1000000)⟩, ⟨457, true, (124961/1000000)⟩, ⟨456, true, (211707/1000000)⟩, ⟨467, true, (82901/500000)⟩, ⟨267, true, (11169/100000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 44, 45, 47, 49, 55, 56, 57, 58, 59, 60, 66, 67, 68, 71, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 39, [80, 77, 26], ⟨48, true, (168849/500000)⟩⟩, ⟨.polynomial 40, [80, 31, 66], ⟨15, true, (356993/1000000)⟩⟩, ⟨.polynomial 103, [16, 79, 30], ⟨58, true, (584299/1000000)⟩⟩, ⟨.polynomial 104, [34, 80, 66], ⟨18, true, (23477/62500)⟩⟩, ⟨.polynomial 91, [81, 15, 60], ⟨689, false, (473811/1000000)⟩⟩, ⟨.polynomial 42, [30, 61, 66], ⟨78, false, (144751/250000)⟩⟩, ⟨.polynomial 45, [57, 35, 25], ⟨278, true, (102489/250000)⟩⟩, ⟨.polynomial 132, [79, 78, 28], ⟨137, true, (160279/500000)⟩⟩]
def state81 : List Endpoint := [⟨137, true, (160279/500000)⟩, ⟨278, true, (102489/250000)⟩, ⟨78, false, (144751/250000)⟩, ⟨689, false, (473811/1000000)⟩, ⟨18, true, (23477/62500)⟩, ⟨58, true, (584299/1000000)⟩, ⟨15, true, (356993/1000000)⟩, ⟨48, true, (168849/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 118, [80, 78, 28], ⟨139, true, (22633/62500)⟩⟩, ⟨.polynomial 94, [59, 33, 71], ⟨469, true, (5779/15625)⟩⟩, ⟨.polynomial 49, [14, 32, 71], ⟨189, true, (381659/1000000)⟩⟩, ⟨.polynomial 50, [30, 73, 72], ⟨689, true, (348943/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (356993/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨15, false, (119193/200000)⟩⟩, ⟨.polynomial 53, [51], ⟨134, false, (689039/1000000)⟩⟩, ⟨.polynomial 54, [47], ⟨135, false, (107597/125000)⟩⟩]
def state82 : List Endpoint := [⟨135, false, (107597/125000)⟩, ⟨134, false, (689039/1000000)⟩, ⟨15, false, (119193/200000)⟩, ⟨13, true, (356993/1000000)⟩, ⟨689, true, (348943/1000000)⟩, ⟨189, true, (381659/1000000)⟩, ⟨469, true, (5779/15625)⟩, ⟨139, true, (22633/62500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [58], ⟨345, false, (58407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [53, 24, 97, 35, 15, 59, 54], ⟨156, true, (367157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 25, 98, 36, 97, 51, 66], ⟨567, true, (109471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [55, 26, 99, 37, 49, 11, 85], ⟨167, true, (67707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [6, 85, 50, 99, 67, 94, 35], ⟨267, true, (112601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [7, 86, 51, 100, 102, 63], ⟨357, true, (48283/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [8, 87, 52, 101, 9, 6], ⟨137, false, (536421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 87, 48, 102, 64, 62, 67], ⟨247, true, (98163/250000)⟩⟩]
def state83 : List Endpoint := [⟨247, true, (98163/250000)⟩, ⟨137, false, (536421/1000000)⟩, ⟨357, true, (48283/250000)⟩, ⟨267, true, (112601/1000000)⟩, ⟨167, true, (67707/500000)⟩, ⟨567, true, (109471/1000000)⟩, ⟨156, true, (367157/1000000)⟩, ⟨345, false, (58407/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 88, 49, 103, 104, 73, 14], ⟨467, true, (21099/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 44, 102, 38, 108, 65, 101], ⟨236, true, (66013/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [82, 14, 37, 103, 82], ⟨69, false, (54319/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [83, 15, 38, 104, 26, 61], ⟨468, true, (153551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [84, 16, 39, 105, 25, 45], ⟨568, true, (15681/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [84, 19, 45, 104, 105, 102, 67], ⟨368, true, (128333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [85, 54, 53, 6, 106, 103, 68], ⟨378, true, (121089/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [77, 50, 60, 10, 77], ⟨268, false, (32771/100000)⟩⟩]
def state84 : List Endpoint := [⟨268, false, (32771/100000)⟩, ⟨378, true, (121089/500000)⟩, ⟨368, true, (128333/1000000)⟩, ⟨568, true, (15681/62500)⟩, ⟨468, true, (153551/1000000)⟩, ⟨69, false, (54319/125000)⟩, ⟨236, true, (66013/500000)⟩, ⟨467, true, (21099/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 20, 48, 61, 71, 100, 99], ⟨456, true, (214307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [87, 94, 56, 26, 72, 101, 100], ⟨457, true, (12533/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [88, 95, 57, 27, 78, 68], ⟨479, true, (1111/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 43, 107, 42, 118, 76, 117], ⟨26, true, (122017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 101, 28, 14, 23, 34], ⟨17, true, (42879/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 17, 108, 109, 79, 15], ⟨356, true, (2441/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 18, 109, 110, 23, 104], ⟨146, false, (433997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [92, 61, 4, 105, 40, 26, 39], ⟨37, true, (19701/50000)⟩⟩]
def state85 : List Endpoint := [⟨37, true, (19701/50000)⟩, ⟨146, false, (433997/1000000)⟩, ⟨356, true, (2441/15625)⟩, ⟨17, true, (42879/250000)⟩, ⟨26, true, (122017/1000000)⟩, ⟨479, true, (1111/10000)⟩, ⟨457, true, (12533/100000)⟩, ⟨456, true, (214307/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨37, true, (19701/50000)⟩, ⟨146, false, (433997/1000000)⟩, ⟨356, true, (2441/15625)⟩, ⟨17, true, (42879/250000)⟩, ⟨26, true, (122017/1000000)⟩, ⟨479, true, (1111/10000)⟩, ⟨457, true, (12533/100000)⟩, ⟨456, true, (214307/1000000)⟩, ⟨268, false, (32771/100000)⟩, ⟨378, true, (121089/500000)⟩, ⟨368, true, (128333/1000000)⟩, ⟨568, true, (15681/62500)⟩, ⟨468, true, (153551/1000000)⟩, ⟨69, false, (54319/125000)⟩, ⟨236, true, (66013/500000)⟩, ⟨467, true, (21099/125000)⟩, ⟨247, true, (98163/250000)⟩, ⟨137, false, (536421/1000000)⟩, ⟨357, true, (48283/250000)⟩, ⟨267, true, (112601/1000000)⟩, ⟨167, true, (67707/500000)⟩, ⟨567, true, (109471/1000000)⟩, ⟨156, true, (367157/1000000)⟩, ⟨345, false, (58407/200000)⟩, ⟨135, false, (107597/125000)⟩, ⟨134, false, (689039/1000000)⟩, ⟨15, false, (119193/200000)⟩, ⟨13, true, (356993/1000000)⟩, ⟨689, true, (348943/1000000)⟩, ⟨189, true, (381659/1000000)⟩, ⟨139, true, (22633/62500)⟩, ⟨689, false, (473811/1000000)⟩, ⟨18, true, (23477/62500)⟩, ⟨48, true, (168849/500000)⟩, ⟨347, true, (861/3125)⟩, ⟨123, true, (242873/1000000)⟩, ⟨178, true, (36383/200000)⟩, ⟨47, true, (110459/500000)⟩, ⟨129, true, (134917/1000000)⟩, ⟨29, true, (1001/8000)⟩, ⟨134, true, (243729/500000)⟩, ⟨69, true, (77421/250000)⟩, ⟨67, true, (158327/1000000)⟩, ⟨56, true, (60377/250000)⟩, ⟨269, true, (23719/125000)⟩, ⟨36, true, (67379/500000)⟩, ⟨678, true, (162943/1000000)⟩, ⟨169, true, (2752/15625)⟩, ⟨179, true, (13343/125000)⟩, ⟨38, true, (32589/250000)⟩, ⟨345, true, (17403/125000)⟩, ⟨248, true, (8819/50000)⟩, ⟨289, true, (35577/50000)⟩, ⟨89, true, (754761/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35, 36, 39, 42, 43, 44, 45, 46, 49, 50, 51, 53, 54, 56, 58, 59, 60, 62, 67, 72, 75, 83, 85, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 48, 5, 68, 33, 32, 53], ⟨78, true, (209607/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [32, 64, 65, 47, 83, 34, 61], ⟨47, false, (212607/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [33, 65, 66, 48, 81, 15], ⟨67, false, (24571/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [34, 66, 67, 49, 44, 56], ⟨79, true, (20893/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [35, 67, 68, 50, 12, 60], ⟨278, false, (29837/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [36, 68, 69, 51, 49, 57], ⟨279, true, (88453/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [37, 69, 70, 52, 53, 35], ⟨179, true, (54741/500000)⟩⟩, ⟨.polynomial 55, [49, 71], ⟨89, true, (758177/1000000)⟩⟩]
def state86 : List Endpoint := [⟨89, true, (758177/1000000)⟩, ⟨179, true, (54741/500000)⟩, ⟨279, true, (88453/500000)⟩, ⟨278, false, (29837/50000)⟩, ⟨79, true, (20893/100000)⟩, ⟨67, false, (24571/100000)⟩, ⟨47, false, (212607/500000)⟩, ⟨78, true, (209607/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 56, [27, 72], ⟨249, true, (712451/1000000)⟩⟩, ⟨.polynomial 57, [28, 73], ⟨289, true, (712451/1000000)⟩⟩, ⟨.polynomial 58, [83, 31], ⟨135, true, (709321/1000000)⟩⟩, ⟨.polynomial 59, [15, 93, 88], ⟨24, true, (308017/1000000)⟩⟩, ⟨.polynomial 133, [57, 55, 14], ⟨35, true, (53249/100000)⟩⟩, ⟨.polynomial 61, [95, 92, 25], ⟨48, true, (339551/1000000)⟩⟩, ⟨.polynomial 62, [51, 10, 19], ⟨49, true, (135237/250000)⟩⟩, ⟨.polynomial 63, [96, 18, 82], ⟨15, true, (89379/250000)⟩⟩]
def state87 : List Endpoint := [⟨15, true, (89379/250000)⟩, ⟨49, true, (135237/250000)⟩, ⟨48, true, (339551/1000000)⟩, ⟨35, true, (53249/100000)⟩, ⟨24, true, (308017/1000000)⟩, ⟨135, true, (709321/1000000)⟩, ⟨289, true, (712451/1000000)⟩, ⟨249, true, (712451/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 105, [59, 95, 27], ⟨58, true, (146351/250000)⟩⟩, ⟨.polynomial 106, [98, 13, 83], ⟨59, true, (39493/100000)⟩⟩, ⟨.polynomial 107, [76, 14, 81], ⟨78, false, (114913/200000)⟩⟩, ⟨.polynomial 65, [33, 38, 92], ⟨237, true, (337627/1000000)⟩⟩, ⟨.polynomial 66, [34, 64, 92], ⟨239, true, (207389/500000)⟩⟩, ⟨.polynomial 67, [98, 97, 28], ⟨245, true, (400307/1000000)⟩⟩, ⟨.polynomial 1, [56, 93, 27], ⟨349, true, (23981/50000)⟩⟩, ⟨.polynomial 68, [97, 96, 43], ⟨137, true, (160707/500000)⟩⟩]
def state88 : List Endpoint := [⟨137, true, (160707/500000)⟩, ⟨349, true, (23981/50000)⟩, ⟨245, true, (400307/1000000)⟩, ⟨239, true, (207389/500000)⟩, ⟨237, true, (337627/1000000)⟩, ⟨78, false, (114913/200000)⟩, ⟨59, true, (39493/100000)⟩, ⟨58, true, (146351/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 69, [98, 34, 89], ⟨138, true, (314333/1000000)⟩⟩, ⟨.polynomial 71, [34, 96, 88], ⟨389, true, (214089/500000)⟩⟩, ⟨.polynomial 72, [32, 94, 93], ⟨145, true, (31133/100000)⟩⟩, ⟨.polynomial 73, [42, 32, 91], ⟨469, true, (93223/250000)⟩⟩, ⟨.polynomial 108, [49, 94, 92], ⟨569, true, (295471/1000000)⟩⟩, ⟨.polynomial 109, [65, 22, 92], ⟨189, true, (384397/1000000)⟩⟩, ⟨.polynomial 128, [114, 22, 69, 79, 91], ⟨28, true, (6529/62500)⟩⟩, ⟨.polynomial 129, [11, 82, 109, 47, 26], ⟨234, true, (80493/500000)⟩⟩]
def state89 : List Endpoint := [⟨234, true, (80493/500000)⟩, ⟨28, true, (6529/62500)⟩, ⟨189, true, (384397/1000000)⟩, ⟨569, true, (295471/1000000)⟩, ⟨469, true, (93223/250000)⟩, ⟨145, true, (31133/100000)⟩, ⟨389, true, (214089/500000)⟩, ⟨138, true, (314333/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 95, [94, 57, 59, 82, 21], ⟨34, false, (781363/1000000)⟩⟩, ⟨.polynomial 76, [83, 8, 108, 22, 58], ⟨358, true, (637/4000)⟩⟩, ⟨.polynomial 110, [23, 107, 52, 108, 51], ⟨356, true, (156459/1000000)⟩⟩, ⟨.polynomial 119, [23, 104, 20, 13, 92], ⟨45, true, (13987/50000)⟩⟩, ⟨.polynomial 77, [4, 106, 14, 111, 59], ⟨248, true, (89373/500000)⟩⟩, ⟨.polynomial 78, [112, 106, 14, 107, 60], ⟨489, true, (182353/1000000)⟩⟩, ⟨.polynomial 13, [25, 105, 119, 27, 64], ⟨357, true, (193783/1000000)⟩⟩, ⟨.polynomial 79, [28, 109, 5, 12, 93], ⟨345, true, (2793/20000)⟩⟩]
def state90 : List Endpoint := [⟨345, true, (2793/20000)⟩, ⟨357, true, (193783/1000000)⟩, ⟨489, true, (182353/1000000)⟩, ⟨248, true, (89373/500000)⟩, ⟨45, true, (13987/50000)⟩, ⟨356, true, (156459/1000000)⟩, ⟨358, true, (637/4000)⟩, ⟨34, false, (781363/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨345, true, (2793/20000)⟩, ⟨357, true, (193783/1000000)⟩, ⟨489, true, (182353/1000000)⟩, ⟨248, true, (89373/500000)⟩, ⟨45, true, (13987/50000)⟩, ⟨356, true, (156459/1000000)⟩, ⟨358, true, (637/4000)⟩, ⟨34, false, (781363/1000000)⟩, ⟨234, true, (80493/500000)⟩, ⟨28, true, (6529/62500)⟩, ⟨189, true, (384397/1000000)⟩, ⟨569, true, (295471/1000000)⟩, ⟨469, true, (93223/250000)⟩, ⟨145, true, (31133/100000)⟩, ⟨389, true, (214089/500000)⟩, ⟨137, true, (160707/500000)⟩, ⟨245, true, (400307/1000000)⟩, ⟨239, true, (207389/500000)⟩, ⟨237, true, (337627/1000000)⟩, ⟨78, false, (114913/200000)⟩, ⟨59, true, (39493/100000)⟩, ⟨58, true, (146351/250000)⟩, ⟨15, true, (89379/250000)⟩, ⟨49, true, (135237/250000)⟩, ⟨48, true, (339551/1000000)⟩, ⟨35, true, (53249/100000)⟩, ⟨24, true, (308017/1000000)⟩, ⟨135, true, (709321/1000000)⟩, ⟨289, true, (712451/1000000)⟩, ⟨249, true, (712451/1000000)⟩, ⟨89, true, (758177/1000000)⟩, ⟨279, true, (88453/500000)⟩, ⟨278, false, (29837/50000)⟩, ⟨67, false, (24571/100000)⟩, ⟨47, false, (212607/500000)⟩, ⟨78, true, (209607/500000)⟩, ⟨37, true, (19701/50000)⟩, ⟨146, false, (433997/1000000)⟩, ⟨26, true, (122017/1000000)⟩, ⟨457, true, (12533/100000)⟩, ⟨456, true, (214307/1000000)⟩, ⟨69, false, (54319/125000)⟩, ⟨236, true, (66013/500000)⟩, ⟨467, true, (21099/125000)⟩, ⟨247, true, (98163/250000)⟩, ⟨267, true, (112601/1000000)⟩, ⟨156, true, (367157/1000000)⟩, ⟨345, false, (58407/200000)⟩, ⟨135, false, (107597/125000)⟩, ⟨134, false, (689039/1000000)⟩, ⟨13, true, (356993/1000000)⟩, ⟨689, true, (348943/1000000)⟩, ⟨139, true, (22633/62500)⟩, ⟨689, false, (473811/1000000)⟩, ⟨347, true, (861/3125)⟩, ⟨123, true, (242873/1000000)⟩, ⟨129, true, (134917/1000000)⟩, ⟨134, true, (243729/500000)⟩, ⟨69, true, (77421/250000)⟩, ⟨56, true, (60377/250000)⟩, ⟨269, true, (23719/125000)⟩, ⟨169, true, (2752/15625)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 41, 44, 46, 47, 53, 54, 55, 56, 59, 62, 63, 64, 65, 67, 68, 70, 71, 74, 75, 78, 80, 81, 83, 84, 87, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 97, [50, 46, 22, 82, 48], ⟨16, true, (190899/1000000)⟩⟩, ⟨.polynomial 98, [51, 76, 23, 16, 49], ⟨17, true, (86033/500000)⟩⟩, ⟨.polynomial 111, [40, 53, 89, 62, 43], ⟨268, true, (34647/250000)⟩⟩, ⟨.polynomial 120, [62, 54, 90, 14, 44], ⟨568, true, (64291/250000)⟩⟩, ⟨.polynomial 18, [13, 18, 34, 90, 68], ⟨38, true, (131477/1000000)⟩⟩, ⟨.polynomial 80, [29, 56, 92, 7, 71], ⟨468, true, (154527/1000000)⟩⟩, ⟨.polynomial 100, [64, 77, 36, 78, 59], ⟨79, true, (131/625)⟩⟩, ⟨.polynomial 81, [36, 78, 38, 9, 71], ⟨479, true, (112399/1000000)⟩⟩]
def state91 : List Endpoint := [⟨479, true, (112399/1000000)⟩, ⟨79, true, (131/625)⟩, ⟨468, true, (154527/1000000)⟩, ⟨38, true, (131477/1000000)⟩, ⟨568, true, (64291/250000)⟩, ⟨268, true, (34647/250000)⟩, ⟨17, true, (86033/500000)⟩, ⟨16, true, (190899/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 112, [68, 79, 36, 80, 61], ⟨279, true, (35417/200000)⟩⟩, ⟨.polynomial 121, [70, 80, 19, 81, 62], ⟨179, true, (5501/50000)⟩⟩, ⟨.polynomial 130, [92, 99, 91, 32, 25, 69, 80], ⟨167, true, (136363/1000000)⟩⟩, ⟨.polynomial 114, [93, 31, 91, 33, 63, 70, 81], ⟨169, true, (89809/500000)⟩⟩, ⟨.polynomial 115, [83, 71, 63, 101, 84, 33, 79], ⟨678, true, (165691/1000000)⟩⟩, ⟨.polynomial 82, [99, 71, 27, 51, 30, 100, 77], ⟨36, true, (5459/40000)⟩⟩, ⟨.polynomial 26, [14, 12, 27, 50, 71, 103, 62], ⟨47, true, (55773/250000)⟩⟩, ⟨.polynomial 125, [93, 8, 17, 104, 92, 50, 49], ⟨589, true, (177413/1000000)⟩⟩]
def state92 : List Endpoint := [⟨589, true, (177413/1000000)⟩, ⟨47, true, (55773/250000)⟩, ⟨36, true, (5459/40000)⟩, ⟨678, true, (165691/1000000)⟩, ⟨169, true, (89809/500000)⟩, ⟨167, true, (136363/1000000)⟩, ⟨179, true, (5501/50000)⟩, ⟨279, true, (35417/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 83, [61, 46, 88, 25, 7, 103, 35], ⟨269, true, (48539/250000)⟩⟩, ⟨.polynomial 29, [44, 55, 39, 59, 67, 101, 87], ⟨126, true, (7619/40000)⟩⟩, ⟨.polynomial 134, [44, 100, 103, 68, 108, 73, 67], ⟨26, true, (122537/1000000)⟩⟩, ⟨.polynomial 84, [23, 101, 59, 69, 109, 46, 68], ⟨56, true, (244527/1000000)⟩⟩, ⟨.polynomial 102, [110, 35, 63, 70, 5, 102, 69], ⟨67, true, (160943/1000000)⟩⟩, ⟨.polynomial 85, [62, 70, 111, 73, 44, 103, 33], ⟨13, false, (577747/1000000)⟩⟩, ⟨.polynomial 85, [112, 74, 34, 72, 45, 104, 71], ⟨69, true, (63017/200000)⟩⟩, ⟨.polynomial 85, [113, 75, 35, 73, 46, 105, 64], ⟨134, true, (62451/125000)⟩⟩]
def state93 : List Endpoint := [⟨134, true, (62451/125000)⟩, ⟨69, true, (63017/200000)⟩, ⟨13, false, (577747/1000000)⟩, ⟨67, true, (160943/1000000)⟩, ⟨56, true, (244527/1000000)⟩, ⟨26, true, (122537/1000000)⟩, ⟨126, true, (7619/40000)⟩, ⟨269, true, (48539/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 122, [115, 36, 80, 114, 112, 109, 61], ⟨29, true, (25749/200000)⟩⟩, ⟨.polynomial 123, [111, 37, 39, 110, 42, 19, 89], ⟨346, true, (158123/1000000)⟩⟩, ⟨.polynomial 124, [117, 18, 114, 70, 1, 102, 60], ⟨129, true, (138619/1000000)⟩⟩, ⟨.polynomial 126, [52, 103, 49, 81, 77, 66, 75], ⟨47, true, (27993/125000)⟩⟩, ⟨.polynomial 88, [106, 43, 34, 104, 111, 103, 75], ⟨178, true, (91343/500000)⟩⟩, ⟨.polynomial 131, [121, 18, 79, 74, 120, 110, 62], ⟨123, true, (250411/1000000)⟩⟩, ⟨.polynomial 90, [38, 101, 74, 44, 48, 32, 94], ⟨347, true, (279139/1000000)⟩⟩, ⟨.polynomial 135, [12, 121, 116], ⟨24, true, (308537/1000000)⟩⟩]
def state94 : List Endpoint := [⟨24, true, (308537/1000000)⟩, ⟨347, true, (279139/1000000)⟩, ⟨123, true, (250411/1000000)⟩, ⟨178, true, (91343/500000)⟩, ⟨47, true, (27993/125000)⟩, ⟨129, true, (138619/1000000)⟩, ⟨346, true, (158123/1000000)⟩, ⟨29, true, (25749/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨24, true, (308537/1000000)⟩, ⟨347, true, (279139/1000000)⟩, ⟨123, true, (250411/1000000)⟩, ⟨178, true, (91343/500000)⟩, ⟨47, true, (27993/125000)⟩, ⟨129, true, (138619/1000000)⟩, ⟨346, true, (158123/1000000)⟩, ⟨29, true, (25749/200000)⟩, ⟨134, true, (62451/125000)⟩, ⟨69, true, (63017/200000)⟩, ⟨13, false, (577747/1000000)⟩, ⟨67, true, (160943/1000000)⟩, ⟨56, true, (244527/1000000)⟩, ⟨26, true, (122537/1000000)⟩, ⟨126, true, (7619/40000)⟩, ⟨269, true, (48539/250000)⟩, ⟨589, true, (177413/1000000)⟩, ⟨36, true, (5459/40000)⟩, ⟨678, true, (165691/1000000)⟩, ⟨169, true, (89809/500000)⟩, ⟨167, true, (136363/1000000)⟩, ⟨179, true, (5501/50000)⟩, ⟨279, true, (35417/200000)⟩, ⟨479, true, (112399/1000000)⟩, ⟨79, true, (131/625)⟩, ⟨468, true, (154527/1000000)⟩, ⟨38, true, (131477/1000000)⟩, ⟨568, true, (64291/250000)⟩, ⟨268, true, (34647/250000)⟩, ⟨17, true, (86033/500000)⟩, ⟨16, true, (190899/1000000)⟩, ⟨345, true, (2793/20000)⟩, ⟨357, true, (193783/1000000)⟩, ⟨489, true, (182353/1000000)⟩, ⟨248, true, (89373/500000)⟩, ⟨356, true, (156459/1000000)⟩, ⟨34, false, (781363/1000000)⟩, ⟨569, true, (295471/1000000)⟩, ⟨145, true, (31133/100000)⟩, ⟨389, true, (214089/500000)⟩, ⟨245, true, (400307/1000000)⟩, ⟨237, true, (337627/1000000)⟩, ⟨135, true, (709321/1000000)⟩, ⟨289, true, (712451/1000000)⟩, ⟨249, true, (712451/1000000)⟩, ⟨89, true, (758177/1000000)⟩, ⟨278, false, (29837/50000)⟩, ⟨457, true, (12533/100000)⟩, ⟨456, true, (214307/1000000)⟩, ⟨467, true, (21099/125000)⟩, ⟨267, true, (112601/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 43, 45, 46, 48, 50, 59, 60, 61, 62, 64, 71, 72, 75, 77, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 38, [17, 79, 6], ⟨34, true, (193799/500000)⟩⟩, ⟨.polynomial 136, [18, 13, 36], ⟨35, true, (537461/1000000)⟩⟩, ⟨.polynomial 127, [19, 11, 71], ⟨39, true, (6807/12500)⟩⟩, ⟨.polynomial 39, [82, 79, 28], ⟨48, true, (340527/1000000)⟩⟩, ⟨.polynomial 40, [82, 33, 68], ⟨15, true, (179033/500000)⟩⟩, ⟨.polynomial 103, [17, 81, 32], ⟨58, true, (594691/1000000)⟩⟩, ⟨.polynomial 104, [36, 82, 68], ⟨18, true, (376899/1000000)⟩⟩, ⟨.polynomial 91, [83, 16, 62], ⟨689, false, (46841/100000)⟩⟩]
def state95 : List Endpoint := [⟨689, false, (46841/100000)⟩, ⟨18, true, (376899/1000000)⟩, ⟨58, true, (594691/1000000)⟩, ⟨15, true, (179033/500000)⟩, ⟨48, true, (340527/1000000)⟩, ⟨39, true, (6807/12500)⟩, ⟨35, true, (537461/1000000)⟩, ⟨34, true, (193799/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 42, [32, 63, 68], ⟨78, false, (114779/200000)⟩⟩, ⟨.polynomial 45, [59, 37, 27], ⟨278, true, (5211/12500)⟩⟩, ⟨.polynomial 132, [81, 80, 30], ⟨137, true, (322363/1000000)⟩⟩, ⟨.polynomial 118, [82, 80, 30], ⟨139, true, (182809/500000)⟩⟩, ⟨.polynomial 94, [61, 35, 73], ⟨469, true, (374191/1000000)⟩⟩, ⟨.polynomial 49, [16, 34, 73], ⟨189, true, (192853/500000)⟩⟩, ⟨.polynomial 50, [32, 75, 74], ⟨689, true, (351691/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (179033/500000)⟩⟩]
def state96 : List Endpoint := [⟨13, true, (179033/500000)⟩, ⟨689, true, (351691/1000000)⟩, ⟨189, true, (192853/500000)⟩, ⟨469, true, (374191/1000000)⟩, ⟨139, true, (182809/500000)⟩, ⟨137, true, (322363/1000000)⟩, ⟨278, true, (5211/12500)⟩, ⟨78, false, (114779/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 52, [26], ⟨15, false, (577747/1000000)⟩⟩, ⟨.polynomial 53, [55], ⟨134, false, (68867/100000)⟩⟩, ⟨.polynomial 54, [49], ⟨135, false, (17207/20000)⟩⟩, ⟨.polynomial 54, [61], ⟨345, false, (290679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 26, 99, 37, 15, 62, 58], ⟨156, true, (368157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 27, 100, 38, 99, 53, 68], ⟨567, true, (55321/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [5, 86, 51, 100, 35, 95, 36], ⟨267, true, (22689/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [6, 87, 52, 101, 21, 65], ⟨357, true, (100347/500000)⟩⟩]
def state97 : List Endpoint := [⟨357, true, (100347/500000)⟩, ⟨267, true, (22689/200000)⟩, ⟨567, true, (55321/500000)⟩, ⟨156, true, (368157/1000000)⟩, ⟨345, false, (290679/1000000)⟩, ⟨135, false, (17207/20000)⟩, ⟨134, false, (68867/100000)⟩, ⟨15, false, (577747/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [7, 88, 53, 102, 8, 5], ⟨137, false, (525731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [81, 88, 49, 103, 25, 65, 69], ⟨247, true, (394597/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [82, 89, 50, 104, 105, 74, 13], ⟨467, true, (171147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 45, 103, 38, 108, 68, 102], ⟨236, true, (132641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [83, 13, 37, 104, 83], ⟨68, false, (209719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [84, 14, 38, 105, 84], ⟨69, false, (107951/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [85, 15, 39, 106, 24, 46], ⟨568, true, (128721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 18, 46, 105, 106, 103, 70], ⟨368, true, (128563/1000000)⟩⟩]
def state98 : List Endpoint := [⟨368, true, (128563/1000000)⟩, ⟨568, true, (128721/500000)⟩, ⟨69, false, (107951/250000)⟩, ⟨68, false, (209719/1000000)⟩, ⟨236, true, (132641/1000000)⟩, ⟨467, true, (171147/1000000)⟩, ⟨247, true, (394597/1000000)⟩, ⟨137, false, (525731/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 55, 54, 6, 107, 104, 71], ⟨378, true, (30487/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [79, 51, 61, 10, 79], ⟨268, false, (79401/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [87, 19, 49, 62, 74, 101, 100], ⟨456, true, (108153/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [88, 95, 57, 25, 75, 102, 101], ⟨457, true, (62803/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [89, 96, 58, 26, 80, 69], ⟨479, true, (28109/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 101, 26, 13, 21, 32], ⟨17, true, (43217/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 58, 108, 109, 80, 14], ⟨356, true, (80489/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 59, 109, 110, 21, 104], ⟨146, false, (107143/250000)⟩⟩]
def state99 : List Endpoint := [⟨146, false, (107143/250000)⟩, ⟨356, true, (80489/500000)⟩, ⟨17, true, (43217/250000)⟩, ⟨479, true, (28109/250000)⟩, ⟨457, true, (62803/500000)⟩, ⟨456, true, (108153/500000)⟩, ⟨268, false, (79401/250000)⟩, ⟨378, true, (30487/125000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨146, false, (107143/250000)⟩, ⟨356, true, (80489/500000)⟩, ⟨17, true, (43217/250000)⟩, ⟨479, true, (28109/250000)⟩, ⟨457, true, (62803/500000)⟩, ⟨456, true, (108153/500000)⟩, ⟨268, false, (79401/250000)⟩, ⟨378, true, (30487/125000)⟩, ⟨368, true, (128563/1000000)⟩, ⟨568, true, (128721/500000)⟩, ⟨69, false, (107951/250000)⟩, ⟨68, false, (209719/1000000)⟩, ⟨236, true, (132641/1000000)⟩, ⟨467, true, (171147/1000000)⟩, ⟨247, true, (394597/1000000)⟩, ⟨137, false, (525731/1000000)⟩, ⟨357, true, (100347/500000)⟩, ⟨267, true, (22689/200000)⟩, ⟨567, true, (55321/500000)⟩, ⟨156, true, (368157/1000000)⟩, ⟨345, false, (290679/1000000)⟩, ⟨135, false, (17207/20000)⟩, ⟨134, false, (68867/100000)⟩, ⟨15, false, (577747/1000000)⟩, ⟨13, true, (179033/500000)⟩, ⟨689, true, (351691/1000000)⟩, ⟨189, true, (192853/500000)⟩, ⟨139, true, (182809/500000)⟩, ⟨137, true, (322363/1000000)⟩, ⟨689, false, (46841/100000)⟩, ⟨18, true, (376899/1000000)⟩, ⟨48, true, (340527/1000000)⟩, ⟨39, true, (6807/12500)⟩, ⟨34, true, (193799/500000)⟩, ⟨24, true, (308537/1000000)⟩, ⟨347, true, (279139/1000000)⟩, ⟨123, true, (250411/1000000)⟩, ⟨178, true, (91343/500000)⟩, ⟨47, true, (27993/125000)⟩, ⟨129, true, (138619/1000000)⟩, ⟨29, true, (25749/200000)⟩, ⟨134, true, (62451/125000)⟩, ⟨69, true, (63017/200000)⟩, ⟨67, true, (160943/1000000)⟩, ⟨56, true, (244527/1000000)⟩, ⟨26, true, (122537/1000000)⟩, ⟨269, true, (48539/250000)⟩, ⟨589, true, (177413/1000000)⟩, ⟨36, true, (5459/40000)⟩, ⟨678, true, (165691/1000000)⟩, ⟨169, true, (89809/500000)⟩, ⟨179, true, (5501/50000)⟩, ⟨38, true, (131477/1000000)⟩, ⟨345, true, (2793/20000)⟩, ⟨248, true, (89373/500000)⟩, ⟨569, true, (295471/1000000)⟩, ⟨289, true, (712451/1000000)⟩, ⟨89, true, (758177/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 61, 66, 71, 74, 77, 83, 85, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 51, 3, 71, 33, 24, 32], ⟨37, true, (397103/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 52, 4, 72, 32, 31, 58], ⟨78, true, (42191/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [31, 69, 70, 51, 87, 33, 66], ⟨47, false, (419879/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [32, 70, 71, 52, 85, 13], ⟨67, false, (60469/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [33, 71, 72, 53, 15, 66], ⟨78, false, (71261/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [34, 72, 73, 54, 47, 62], ⟨79, true, (213089/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [35, 73, 74, 55, 12, 66], ⟨278, false, (147877/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [36, 74, 75, 56, 53, 63], ⟨279, true, (180001/1000000)⟩⟩]
def state100 : List Endpoint := [⟨279, true, (180001/1000000)⟩, ⟨278, false, (147877/250000)⟩, ⟨79, true, (213089/1000000)⟩, ⟨78, false, (71261/125000)⟩, ⟨67, false, (60469/250000)⟩, ⟨47, false, (419879/1000000)⟩, ⟨78, true, (42191/100000)⟩, ⟨37, true, (397103/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [37, 75, 76, 57, 63, 55], ⟨579, true, (1467/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [38, 76, 77, 58, 59, 35], ⟨179, true, (112241/1000000)⟩⟩, ⟨.polynomial 55, [53, 78], ⟨89, true, (760793/1000000)⟩⟩, ⟨.polynomial 56, [28, 79], ⟨249, true, (142659/200000)⟩⟩, ⟨.polynomial 57, [29, 80], ⟨289, true, (142659/200000)⟩⟩, ⟨.polynomial 58, [89, 31], ⟨135, true, (177623/250000)⟩⟩, ⟨.polynomial 133, [62, 58, 15], ⟨35, true, (27099/50000)⟩⟩, ⟨.polynomial 62, [53, 9, 18], ⟨49, true, (549469/1000000)⟩⟩]
def state101 : List Endpoint := [⟨49, true, (549469/1000000)⟩, ⟨35, true, (27099/50000)⟩, ⟨135, true, (177623/250000)⟩, ⟨289, true, (142659/200000)⟩, ⟨249, true, (142659/200000)⟩, ⟨89, true, (760793/1000000)⟩, ⟨179, true, (112241/1000000)⟩, ⟨579, true, (1467/15625)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 63, [100, 18, 86], ⟨15, true, (89717/250000)⟩⟩, ⟨.polynomial 105, [61, 99, 26], ⟨58, true, (594969/1000000)⟩⟩, ⟨.polynomial 106, [102, 12, 9], ⟨59, true, (399977/1000000)⟩⟩, ⟨.polynomial 65, [31, 36, 95], ⟨237, true, (169543/500000)⟩⟩, ⟨.polynomial 66, [32, 66, 95], ⟨239, true, (419797/1000000)⟩⟩, ⟨.polynomial 67, [101, 100, 26], ⟨245, true, (201153/500000)⟩⟩, ⟨.polynomial 1, [57, 96, 25], ⟨349, true, (19383/40000)⟩⟩, ⟨.polynomial 69, [100, 31, 92], ⟨138, true, (314563/1000000)⟩⟩]
def state102 : List Endpoint := [⟨138, true, (314563/1000000)⟩, ⟨349, true, (19383/40000)⟩, ⟨245, true, (201153/500000)⟩, ⟨239, true, (419797/1000000)⟩, ⟨237, true, (169543/500000)⟩, ⟨59, true, (399977/1000000)⟩, ⟨58, true, (594969/1000000)⟩, ⟨15, true, (89717/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 71, [31, 98, 91], ⟨389, true, (53737/125000)⟩⟩, ⟨.polynomial 72, [29, 96, 95], ⟨145, true, (155803/500000)⟩⟩, ⟨.polynomial 73, [39, 29, 94], ⟨469, true, (376583/1000000)⟩⟩, ⟨.polynomial 108, [45, 18, 95], ⟨569, true, (29753/100000)⟩⟩, ⟨.polynomial 109, [65, 18, 95], ⟨189, true, (387927/1000000)⟩⟩, ⟨.polynomial 128, [116, 18, 69, 81, 94], ⟨28, true, (105499/1000000)⟩⟩, ⟨.polynomial 129, [10, 84, 111, 44, 23], ⟨234, true, (164507/1000000)⟩⟩, ⟨.polynomial 95, [97, 53, 55, 84, 17], ⟨34, false, (155839/200000)⟩⟩]
def state103 : List Endpoint := [⟨34, false, (155839/200000)⟩, ⟨234, true, (164507/1000000)⟩, ⟨28, true, (105499/1000000)⟩, ⟨189, true, (387927/1000000)⟩, ⟨569, true, (29753/100000)⟩, ⟨469, true, (376583/1000000)⟩, ⟨145, true, (155803/500000)⟩, ⟨389, true, (53737/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 76, [85, 8, 110, 18, 54], ⟨358, true, (79867/500000)⟩⟩, ⟨.polynomial 110, [19, 109, 49, 110, 48], ⟨356, true, (32237/200000)⟩⟩, ⟨.polynomial 119, [68, 106, 18, 12, 95], ⟨45, true, (14247/50000)⟩⟩, ⟨.polynomial 78, [113, 107, 12, 108, 55], ⟨489, true, (184789/1000000)⟩⟩, ⟨.polynomial 13, [21, 106, 120, 22, 59], ⟨357, true, (20161/100000)⟩⟩, ⟨.polynomial 79, [23, 110, 4, 11, 95], ⟨345, true, (140017/1000000)⟩⟩, ⟨.polynomial 97, [62, 57, 21, 115, 59], ⟨16, true, (192013/1000000)⟩⟩, ⟨.polynomial 98, [63, 109, 22, 67, 60], ⟨17, true, (10823/62500)⟩⟩]
def state104 : List Endpoint := [⟨17, true, (10823/62500)⟩, ⟨16, true, (192013/1000000)⟩, ⟨345, true, (140017/1000000)⟩, ⟨357, true, (20161/100000)⟩, ⟨489, true, (184789/1000000)⟩, ⟨45, true, (14247/50000)⟩, ⟨356, true, (32237/200000)⟩, ⟨358, true, (79867/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨17, true, (10823/62500)⟩, ⟨16, true, (192013/1000000)⟩, ⟨345, true, (140017/1000000)⟩, ⟨357, true, (20161/100000)⟩, ⟨489, true, (184789/1000000)⟩, ⟨45, true, (14247/50000)⟩, ⟨356, true, (32237/200000)⟩, ⟨358, true, (79867/500000)⟩, ⟨34, false, (155839/200000)⟩, ⟨234, true, (164507/1000000)⟩, ⟨28, true, (105499/1000000)⟩, ⟨189, true, (387927/1000000)⟩, ⟨569, true, (29753/100000)⟩, ⟨469, true, (376583/1000000)⟩, ⟨145, true, (155803/500000)⟩, ⟨389, true, (53737/125000)⟩, ⟨245, true, (201153/500000)⟩, ⟨239, true, (419797/1000000)⟩, ⟨237, true, (169543/500000)⟩, ⟨59, true, (399977/1000000)⟩, ⟨58, true, (594969/1000000)⟩, ⟨15, true, (89717/250000)⟩, ⟨49, true, (549469/1000000)⟩, ⟨35, true, (27099/50000)⟩, ⟨135, true, (177623/250000)⟩, ⟨289, true, (142659/200000)⟩, ⟨249, true, (142659/200000)⟩, ⟨89, true, (760793/1000000)⟩, ⟨279, true, (180001/1000000)⟩, ⟨78, false, (71261/125000)⟩, ⟨67, false, (60469/250000)⟩, ⟨47, false, (419879/1000000)⟩, ⟨78, true, (42191/100000)⟩, ⟨37, true, (397103/1000000)⟩, ⟨146, false, (107143/250000)⟩, ⟨457, true, (62803/500000)⟩, ⟨456, true, (108153/500000)⟩, ⟨69, false, (107951/250000)⟩, ⟨236, true, (132641/1000000)⟩, ⟨467, true, (171147/1000000)⟩, ⟨247, true, (394597/1000000)⟩, ⟨267, true, (22689/200000)⟩, ⟨567, true, (55321/500000)⟩, ⟨345, false, (290679/1000000)⟩, ⟨135, false, (17207/20000)⟩, ⟨134, false, (68867/100000)⟩, ⟨13, true, (179033/500000)⟩, ⟨689, true, (351691/1000000)⟩, ⟨139, true, (182809/500000)⟩, ⟨137, true, (322363/1000000)⟩, ⟨689, false, (46841/100000)⟩, ⟨24, true, (308537/1000000)⟩, ⟨347, true, (279139/1000000)⟩, ⟨123, true, (250411/1000000)⟩, ⟨129, true, (138619/1000000)⟩, ⟨134, true, (62451/125000)⟩, ⟨69, true, (63017/200000)⟩, ⟨56, true, (244527/1000000)⟩, ⟨26, true, (122537/1000000)⟩, ⟨589, true, (177413/1000000)⟩, ⟨169, true, (89809/500000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 36, 37, 38, 39, 40, 44, 45, 50, 52, 53, 54, 57, 58, 60, 61, 62, 64, 65, 67, 68, 69, 74, 75, 76, 79, 81, 82, 84, 85, 87, 90, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 137, [58, 71, 56, 41, 30], ⟨269, true, (12181/62500)⟩⟩, ⟨.polynomial 111, [59, 48, 86, 0, 38], ⟨268, true, (70889/500000)⟩⟩, ⟨.polynomial 16, [90, 49, 87, 15, 39], ⟨468, true, (39213/250000)⟩⟩, ⟨.polynomial 120, [60, 50, 88, 15, 40], ⟨568, true, (6581/25000)⟩⟩, ⟨.polynomial 18, [14, 19, 31, 88, 67], ⟨38, true, (132467/1000000)⟩⟩, ⟨.polynomial 100, [61, 75, 32, 76, 55], ⟨79, true, (213609/1000000)⟩⟩, ⟨.polynomial 81, [32, 76, 34, 10, 69], ⟨479, true, (3551/31250)⟩⟩, ⟨.polynomial 112, [6, 77, 32, 78, 57], ⟨279, true, (36063/200000)⟩⟩]
def state105 : List Endpoint := [⟨279, true, (36063/200000)⟩, ⟨479, true, (3551/31250)⟩, ⟨79, true, (213609/1000000)⟩, ⟨38, true, (132467/1000000)⟩, ⟨568, true, (6581/25000)⟩, ⟨468, true, (39213/250000)⟩, ⟨268, true, (70889/500000)⟩, ⟨269, true, (12181/62500)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 138, [20, 78, 67, 79, 58], ⟨579, true, (94297/1000000)⟩⟩, ⟨.polynomial 121, [69, 79, 20, 80, 59], ⟨179, true, (56341/500000)⟩⟩, ⟨.polynomial 130, [90, 97, 89, 31, 59, 67, 79], ⟨167, true, (137879/1000000)⟩⟩, ⟨.polynomial 114, [91, 30, 89, 32, 59, 68, 80], ⟨169, true, (91259/500000)⟩⟩, ⟨.polynomial 115, [82, 69, 59, 99, 83, 32, 78], ⟨678, true, (167851/1000000)⟩⟩, ⟨.polynomial 82, [97, 69, 28, 71, 30, 98, 76], ⟨36, true, (5523/40000)⟩⟩, ⟨.polynomial 26, [16, 14, 28, 47, 69, 101, 58], ⟨47, true, (56503/250000)⟩⟩, ⟨.polynomial 125, [91, 9, 19, 102, 90, 47, 46], ⟨589, true, (181691/1000000)⟩⟩]
def state106 : List Endpoint := [⟨589, true, (181691/1000000)⟩, ⟨47, true, (56503/250000)⟩, ⟨36, true, (5523/40000)⟩, ⟨678, true, (167851/1000000)⟩, ⟨169, true, (91259/500000)⟩, ⟨167, true, (137879/1000000)⟩, ⟨179, true, (56341/500000)⟩, ⟨579, true, (94297/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 83, [57, 43, 87, 26, 8, 101, 45], ⟨269, true, (9901/50000)⟩⟩, ⟨.polynomial 29, [41, 75, 38, 55, 63, 99, 86], ⟨126, true, (191629/1000000)⟩⟩, ⟨.polynomial 134, [69, 98, 101, 64, 106, 71, 63], ⟨26, true, (30959/250000)⟩⟩, ⟨.polynomial 84, [24, 99, 55, 65, 107, 43, 64], ⟨56, true, (246891/1000000)⟩⟩, ⟨.polynomial 102, [108, 69, 59, 66, 5, 100, 65], ⟨67, true, (1019/6250)⟩⟩, ⟨.polynomial 85, [58, 66, 109, 69, 43, 101, 34], ⟨13, false, (563667/1000000)⟩⟩, ⟨.polynomial 85, [110, 70, 35, 68, 44, 102, 67], ⟨69, true, (511/1600)⟩⟩, ⟨.polynomial 122, [112, 36, 77, 111, 109, 106, 57], ⟨29, true, (131979/1000000)⟩⟩]
def state107 : List Endpoint := [⟨29, true, (131979/1000000)⟩, ⟨69, true, (511/1600)⟩, ⟨13, false, (563667/1000000)⟩, ⟨67, true, (1019/6250)⟩, ⟨56, true, (246891/1000000)⟩, ⟨26, true, (30959/250000)⟩, ⟨126, true, (191629/1000000)⟩, ⟨269, true, (9901/50000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 123, [108, 37, 39, 107, 41, 21, 87], ⟨346, true, (32139/200000)⟩⟩, ⟨.polynomial 126, [48, 99, 46, 77, 71, 60, 69], ⟨47, true, (45459/200000)⟩⟩, ⟨.polynomial 88, [102, 75, 33, 100, 107, 99, 69], ⟨178, true, (45999/250000)⟩⟩, ⟨.polynomial 90, [36, 97, 67, 42, 45, 31, 90], ⟨347, true, (141241/500000)⟩⟩, ⟨.polynomial 135, [9, 116, 111], ⟨24, true, (77459/250000)⟩⟩, ⟨.polynomial 136, [15, 9, 35], ⟨35, true, (546151/1000000)⟩⟩, ⟨.polynomial 39, [118, 115, 27], ⟨48, true, (85713/250000)⟩⟩, ⟨.polynomial 40, [118, 31, 104], ⟨15, true, (5612/15625)⟩⟩]
def state108 : List Endpoint := [⟨15, true, (5612/15625)⟩, ⟨48, true, (85713/250000)⟩, ⟨35, true, (546151/1000000)⟩, ⟨24, true, (77459/250000)⟩, ⟨347, true, (141241/500000)⟩, ⟨178, true, (45999/250000)⟩, ⟨47, true, (45459/200000)⟩, ⟨346, true, (32139/200000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨15, true, (5612/15625)⟩, ⟨48, true, (85713/250000)⟩, ⟨35, true, (546151/1000000)⟩, ⟨24, true, (77459/250000)⟩, ⟨347, true, (141241/500000)⟩, ⟨178, true, (45999/250000)⟩, ⟨47, true, (45459/200000)⟩, ⟨346, true, (32139/200000)⟩, ⟨29, true, (131979/1000000)⟩, ⟨69, true, (511/1600)⟩, ⟨13, false, (563667/1000000)⟩, ⟨67, true, (1019/6250)⟩, ⟨56, true, (246891/1000000)⟩, ⟨26, true, (30959/250000)⟩, ⟨126, true, (191629/1000000)⟩, ⟨269, true, (9901/50000)⟩, ⟨589, true, (181691/1000000)⟩, ⟨36, true, (5523/40000)⟩, ⟨678, true, (167851/1000000)⟩, ⟨169, true, (91259/500000)⟩, ⟨167, true, (137879/1000000)⟩, ⟨179, true, (56341/500000)⟩, ⟨579, true, (94297/1000000)⟩, ⟨279, true, (36063/200000)⟩, ⟨479, true, (3551/31250)⟩, ⟨79, true, (213609/1000000)⟩, ⟨38, true, (132467/1000000)⟩, ⟨568, true, (6581/25000)⟩, ⟨268, true, (70889/500000)⟩, ⟨17, true, (10823/62500)⟩, ⟨16, true, (192013/1000000)⟩, ⟨345, true, (140017/1000000)⟩, ⟨357, true, (20161/100000)⟩, ⟨489, true, (184789/1000000)⟩, ⟨34, false, (155839/200000)⟩, ⟨145, true, (155803/500000)⟩, ⟨389, true, (53737/125000)⟩, ⟨245, true, (201153/500000)⟩, ⟨237, true, (169543/500000)⟩, ⟨135, true, (177623/250000)⟩, ⟨289, true, (142659/200000)⟩, ⟨249, true, (142659/200000)⟩, ⟨457, true, (62803/500000)⟩, ⟨456, true, (108153/500000)⟩, ⟨467, true, (171147/1000000)⟩, ⟨267, true, (22689/200000)⟩, ⟨567, true, (55321/500000)⟩, ⟨689, true, (351691/1000000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 40, 46, 47, 48, 50, 56, 57, 58, 67, 68, 71, 73, 74, 79, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 103, [12, 72, 27], ⟨58, true, (603131/1000000)⟩⟩, ⟨.polynomial 104, [31, 73, 60], ⟨18, true, (378013/1000000)⟩⟩, ⟨.polynomial 91, [74, 11, 49], ⟨89, true, (382033/500000)⟩⟩, ⟨.polynomial 91, [75, 12, 55], ⟨689, false, (11603/25000)⟩⟩, ⟨.polynomial 42, [29, 56, 61], ⟨78, false, (284943/500000)⟩⟩, ⟨.polynomial 45, [50, 33, 23], ⟨278, true, (211537/500000)⟩⟩, ⟨.polynomial 132, [73, 72, 26], ⟨137, true, (323879/1000000)⟩⟩, ⟨.polynomial 118, [74, 72, 26], ⟨139, true, (184259/500000)⟩⟩]
def state109 : List Endpoint := [⟨139, true, (184259/500000)⟩, ⟨137, true, (323879/1000000)⟩, ⟨278, true, (211537/500000)⟩, ⟨78, false, (284943/500000)⟩, ⟨689, false, (11603/25000)⟩, ⟨89, true, (382033/500000)⟩, ⟨18, true, (378013/1000000)⟩, ⟨58, true, (603131/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 94, [52, 32, 66], ⟨469, true, (377779/1000000)⟩⟩, ⟨.polynomial 139, [55, 31, 67], ⟨569, true, (297939/1000000)⟩⟩, ⟨.polynomial 49, [15, 31, 67], ⟨189, true, (194839/500000)⟩⟩, ⟨.polynomial 50, [29, 69, 68], ⟨689, true, (353851/1000000)⟩⟩, ⟨.polynomial 52, [12], ⟨13, true, (5612/15625)⟩⟩, ⟨.polynomial 52, [23], ⟨15, false, (563667/1000000)⟩⟩, ⟨.polynomial 53, [49], ⟨134, false, (344197/500000)⟩⟩, ⟨.polynomial 54, [46], ⟨135, false, (859983/1000000)⟩⟩]
def state110 : List Endpoint := [⟨135, false, (859983/1000000)⟩, ⟨134, false, (344197/500000)⟩, ⟨15, false, (563667/1000000)⟩, ⟨13, true, (5612/15625)⟩, ⟨689, true, (353851/1000000)⟩, ⟨189, true, (194839/500000)⟩, ⟨569, true, (297939/1000000)⟩, ⟨469, true, (377779/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 54, [55], ⟨345, false, (72377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 24, 92, 34, 91, 49, 59], ⟨567, true, (5587/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [4, 78, 47, 92, 31, 87, 32], ⟨267, true, (2859/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [5, 79, 48, 93, 21, 58], ⟨357, true, (103667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [6, 80, 49, 94, 7, 4], ⟨137, false, (103389/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 43, 46, 95, 24, 58, 62], ⟨247, true, (49577/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [75, 44, 47, 96, 97, 65, 13], ⟨467, true, (173037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 41, 95, 34, 100, 61, 94], ⟨236, true, (66579/500000)⟩⟩]
def state111 : List Endpoint := [⟨236, true, (66579/500000)⟩, ⟨467, true, (173037/1000000)⟩, ⟨247, true, (49577/125000)⟩, ⟨137, false, (103389/200000)⟩, ⟨357, true, (103667/500000)⟩, ⟨267, true, (2859/25000)⟩, ⟨567, true, (5587/50000)⟩, ⟨345, false, (72377/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [76, 12, 33, 96, 76], ⟨68, false, (203269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [77, 13, 34, 97, 77], ⟨69, false, (107411/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [77, 17, 41, 96, 97, 94, 62], ⟨368, true, (64373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 51, 50, 5, 98, 95, 63], ⟨378, true, (122723/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [78, 16, 43, 56, 65, 91, 90], ⟨456, true, (21787/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 86, 52, 23, 66, 92, 91], ⟨457, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [80, 87, 53, 24, 71, 63], ⟨479, true, (113699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 91, 24, 11, 18, 31], ⟨17, true, (174107/1000000)⟩⟩]
def state112 : List Endpoint := [⟨17, true, (174107/1000000)⟩, ⟨479, true, (113699/1000000)⟩, ⟨457, true, (62909/500000)⟩, ⟨456, true, (21787/100000)⟩, ⟨378, true, (122723/500000)⟩, ⟨368, true, (64373/500000)⟩, ⟨69, false, (107411/250000)⟩, ⟨68, false, (203269/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨17, true, (174107/1000000)⟩, ⟨479, true, (113699/1000000)⟩, ⟨457, true, (62909/500000)⟩, ⟨456, true, (21787/100000)⟩, ⟨378, true, (122723/500000)⟩, ⟨368, true, (64373/500000)⟩, ⟨69, false, (107411/250000)⟩, ⟨68, false, (203269/1000000)⟩, ⟨236, true, (66579/500000)⟩, ⟨467, true, (173037/1000000)⟩, ⟨137, false, (103389/200000)⟩, ⟨357, true, (103667/500000)⟩, ⟨267, true, (2859/25000)⟩, ⟨567, true, (5587/50000)⟩, ⟨345, false, (72377/250000)⟩, ⟨135, false, (859983/1000000)⟩, ⟨134, false, (344197/500000)⟩, ⟨13, true, (5612/15625)⟩, ⟨689, true, (353851/1000000)⟩, ⟨189, true, (194839/500000)⟩, ⟨569, true, (297939/1000000)⟩, ⟨139, true, (184259/500000)⟩, ⟨137, true, (323879/1000000)⟩, ⟨689, false, (11603/25000)⟩, ⟨89, true, (382033/500000)⟩, ⟨18, true, (378013/1000000)⟩, ⟨58, true, (603131/1000000)⟩, ⟨48, true, (85713/250000)⟩, ⟨24, true, (77459/250000)⟩, ⟨347, true, (141241/500000)⟩, ⟨178, true, (45999/250000)⟩, ⟨47, true, (45459/200000)⟩, ⟨29, true, (131979/1000000)⟩, ⟨69, true, (511/1600)⟩, ⟨56, true, (246891/1000000)⟩, ⟨26, true, (30959/250000)⟩, ⟨269, true, (9901/50000)⟩, ⟨589, true, (181691/1000000)⟩, ⟨678, true, (167851/1000000)⟩, ⟨169, true, (91259/500000)⟩, ⟨179, true, (56341/500000)⟩, ⟨38, true, (132467/1000000)⟩, ⟨345, true, (140017/1000000)⟩, ⟨289, true, (142659/200000)⟩, ⟨158, false, (52126562111/63001000000)⟩, ⟨149, false, (263758018003/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 28, 29, 30, 31, 33, 35, 36, 37, 38, 40, 41, 44, 45, 47, 48, 50, 51, 53, 58, 63, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 40, 1, 57, 27, 25, 24], ⟨78, true, (424689/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [24, 54, 55, 39, 72, 28, 51], ⟨47, false, (415537/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [25, 55, 56, 40, 70, 8], ⟨67, false, (119413/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [26, 56, 57, 41, 10, 51], ⟨78, false, (565963/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [27, 57, 58, 42, 37, 28], ⟨79, true, (217099/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [28, 58, 59, 43, 41, 48], ⟨279, true, (11413/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [29, 59, 60, 44, 26, 43], ⟨579, true, (96107/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [30, 60, 61, 45, 46, 26], ⟨179, true, (3583/31250)⟩⟩]
def state113 : List Endpoint := [⟨179, true, (3583/31250)⟩, ⟨579, true, (96107/1000000)⟩, ⟨279, true, (11413/62500)⟩, ⟨79, true, (217099/1000000)⟩, ⟨78, false, (565963/1000000)⟩, ⟨67, false, (119413/500000)⟩, ⟨47, false, (415537/1000000)⟩, ⟨78, true, (424689/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 56, [20, 62], ⟨249, true, (71421/100000)⟩⟩, ⟨.polynomial 57, [21, 63], ⟨289, true, (71421/100000)⟩⟩, ⟨.polynomial 58, [72, 23], ⟨135, true, (71159/100000)⟩⟩, ⟨.polynomial 62, [42, 6, 12], ⟨49, true, (558093/1000000)⟩⟩, ⟨.polynomial 63, [82, 12, 68], ⟨15, true, (360107/1000000)⟩⟩, ⟨.polynomial 0, [81, 46, 31], ⟨89, true, (383113/500000)⟩⟩, ⟨.polynomial 66, [22, 50, 75], ⟨239, true, (212089/500000)⟩⟩, ⟨.polynomial 67, [81, 80, 18], ⟨245, true, (40387/100000)⟩⟩]
def state114 : List Endpoint := [⟨245, true, (40387/100000)⟩, ⟨239, true, (212089/500000)⟩, ⟨89, true, (383113/500000)⟩, ⟨15, true, (360107/1000000)⟩, ⟨49, true, (558093/1000000)⟩, ⟨135, true, (71159/100000)⟩, ⟨289, true, (71421/100000)⟩, ⟨249, true, (71421/100000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 1, [45, 76, 17], ⟨349, true, (489181/1000000)⟩⟩, ⟨.polynomial 69, [80, 22, 72], ⟨138, true, (157373/500000)⟩⟩, ⟨.polynomial 71, [22, 78, 71], ⟨389, true, (215723/500000)⟩⟩, ⟨.polynomial 72, [21, 76, 75], ⟨145, true, (155909/500000)⟩⟩, ⟨.polynomial 73, [29, 21, 74], ⟨469, true, (47467/125000)⟩⟩, ⟨.polynomial 108, [34, 14, 75], ⟨569, true, (300847/1000000)⟩⟩, ⟨.polynomial 109, [52, 14, 75], ⟨189, true, (97913/250000)⟩⟩, ⟨.polynomial 128, [96, 9, 55, 64, 74], ⟨28, true, (4271/40000)⟩⟩]
def state115 : List Endpoint := [⟨28, true, (4271/40000)⟩, ⟨189, true, (97913/250000)⟩, ⟨569, true, (300847/1000000)⟩, ⟨469, true, (47467/125000)⟩, ⟨145, true, (155909/500000)⟩, ⟨389, true, (215723/500000)⟩, ⟨138, true, (157373/500000)⟩, ⟨349, true, (489181/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 95, [76, 40, 41, 66, 13], ⟨34, false, (777251/1000000)⟩⟩, ⟨.polynomial 76, [67, 7, 89, 14, 41], ⟨358, true, (160151/1000000)⟩⟩, ⟨.polynomial 110, [15, 88, 37, 89, 36], ⟨356, true, (165317/1000000)⟩⟩, ⟨.polynomial 119, [55, 85, 15, 11, 74], ⟨45, true, (18127/62500)⟩⟩, ⟨.polynomial 78, [92, 86, 11, 87, 42], ⟨489, true, (23377/125000)⟩⟩, ⟨.polynomial 79, [18, 88, 3, 9, 73], ⟨345, true, (140339/1000000)⟩⟩, ⟨.polynomial 98, [47, 86, 17, 52, 45], ⟨17, true, (174461/1000000)⟩⟩, ⟨.polynomial 137, [66, 85, 64, 43, 28], ⟨269, true, (3143/15625)⟩⟩]
def state116 : List Endpoint := [⟨269, true, (3143/15625)⟩, ⟨17, true, (174461/1000000)⟩, ⟨345, true, (140339/1000000)⟩, ⟨489, true, (23377/125000)⟩, ⟨45, true, (18127/62500)⟩, ⟨356, true, (165317/1000000)⟩, ⟨358, true, (160151/1000000)⟩, ⟨34, false, (777251/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨269, true, (3143/15625)⟩, ⟨17, true, (174461/1000000)⟩, ⟨345, true, (140339/1000000)⟩, ⟨489, true, (23377/125000)⟩, ⟨45, true, (18127/62500)⟩, ⟨356, true, (165317/1000000)⟩, ⟨34, false, (777251/1000000)⟩, ⟨28, true, (4271/40000)⟩, ⟨189, true, (97913/250000)⟩, ⟨569, true, (300847/1000000)⟩, ⟨469, true, (47467/125000)⟩, ⟨145, true, (155909/500000)⟩, ⟨389, true, (215723/500000)⟩, ⟨239, true, (212089/500000)⟩, ⟨89, true, (383113/500000)⟩, ⟨15, true, (360107/1000000)⟩, ⟨49, true, (558093/1000000)⟩, ⟨135, true, (71159/100000)⟩, ⟨289, true, (71421/100000)⟩, ⟨249, true, (71421/100000)⟩, ⟨279, true, (11413/62500)⟩, ⟨78, false, (565963/1000000)⟩, ⟨47, false, (415537/1000000)⟩, ⟨78, true, (424689/1000000)⟩, ⟨456, true, (21787/100000)⟩, ⟨69, false, (107411/250000)⟩, ⟨236, true, (66579/500000)⟩, ⟨467, true, (173037/1000000)⟩, ⟨267, true, (2859/25000)⟩, ⟨567, true, (5587/50000)⟩, ⟨134, false, (344197/500000)⟩, ⟨13, true, (5612/15625)⟩, ⟨689, true, (353851/1000000)⟩, ⟨139, true, (184259/500000)⟩, ⟨137, true, (323879/1000000)⟩, ⟨689, false, (11603/25000)⟩, ⟨58, true, (603131/1000000)⟩, ⟨69, true, (511/1600)⟩, ⟨56, true, (246891/1000000)⟩, ⟨26, true, (30959/250000)⟩, ⟨589, true, (181691/1000000)⟩, ⟨169, true, (91259/500000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 26, 28, 30, 31, 35, 38, 40, 41, 44, 45, 48, 49, 50, 53, 54, 55, 58, 65, 66, 67, 69, 71, 78, 80, 81, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 16, [62, 32, 59, 10, 25], ⟨468, true, (15879/100000)⟩⟩, ⟨.polynomial 100, [38, 47, 15, 48, 36], ⟨79, true, (217531/1000000)⟩⟩, ⟨.polynomial 81, [21, 48, 22, 5, 44], ⟨479, true, (114743/1000000)⟩⟩, ⟨.polynomial 112, [3, 49, 21, 50, 38], ⟨279, true, (183419/1000000)⟩⟩, ⟨.polynomial 138, [13, 50, 44, 51, 39], ⟨579, true, (9669/100000)⟩⟩, ⟨.polynomial 121, [46, 51, 13, 52, 40], ⟨179, true, (115051/1000000)⟩⟩, ⟨.polynomial 130, [60, 67, 59, 21, 40, 44, 51], ⟨167, true, (139307/1000000)⟩⟩, ⟨.polynomial 115, [53, 45, 39, 68, 54, 43, 51], ⟨678, true, (169639/1000000)⟩⟩]
def state117 : List Endpoint := [⟨678, true, (169639/1000000)⟩, ⟨167, true, (139307/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨579, true, (9669/100000)⟩, ⟨279, true, (183419/1000000)⟩, ⟨479, true, (114743/1000000)⟩, ⟨79, true, (217531/1000000)⟩, ⟨468, true, (15879/100000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 82, [66, 45, 20, 47, 21, 67, 50], ⟨36, true, (139851/1000000)⟩⟩, ⟨.polynomial 125, [60, 7, 12, 70, 59, 32, 31], ⟨589, true, (46397/250000)⟩⟩, ⟨.polynomial 83, [38, 24, 57, 17, 6, 69, 31], ⟨269, true, (20251/100000)⟩⟩, ⟨.polynomial 84, [15, 65, 35, 42, 73, 28, 41], ⟨56, true, (248989/1000000)⟩⟩, ⟨.polynomial 85, [37, 42, 74, 45, 28, 66, 22], ⟨13, false, (110387/200000)⟩⟩, ⟨.polynomial 85, [75, 46, 23, 44, 29, 67, 43], ⟨69, true, (80827/250000)⟩⟩, ⟨.polynomial 123, [72, 24, 26, 71, 27, 13, 56], ⟨346, true, (40729/250000)⟩⟩, ⟨.polynomial 136, [6, 3, 20], ⟨35, true, (554157/1000000)⟩⟩]
def state118 : List Endpoint := [⟨35, true, (554157/1000000)⟩, ⟨346, true, (40729/250000)⟩, ⟨69, true, (80827/250000)⟩, ⟨13, false, (110387/200000)⟩, ⟨56, true, (248989/1000000)⟩, ⟨269, true, (20251/100000)⟩, ⟨589, true, (46397/250000)⟩, ⟨36, true, (139851/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨35, true, (554157/1000000)⟩, ⟨346, true, (40729/250000)⟩, ⟨69, true, (80827/250000)⟩, ⟨13, false, (110387/200000)⟩, ⟨269, true, (20251/100000)⟩, ⟨589, true, (46397/250000)⟩, ⟨36, true, (139851/1000000)⟩, ⟨678, true, (169639/1000000)⟩, ⟨167, true, (139307/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨579, true, (9669/100000)⟩, ⟨479, true, (114743/1000000)⟩, ⟨79, true, (217531/1000000)⟩, ⟨468, true, (15879/100000)⟩, ⟨17, true, (174461/1000000)⟩, ⟨345, true, (140339/1000000)⟩, ⟨356, true, (165317/1000000)⟩, ⟨34, false, (777251/1000000)⟩, ⟨145, true, (155909/500000)⟩, ⟨135, true, (71159/100000)⟩, ⟨289, true, (71421/100000)⟩, ⟨236, true, (66579/500000)⟩, ⟨467, true, (173037/1000000)⟩, ⟨567, true, (5587/50000)⟩, ⟨689, true, (353851/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 27, 33, 34, 42, 43, 45, 48, 59, 62, 63, 64, 65, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 127, [6, 2, 30], ⟨39, true, (556159/1000000)⟩⟩, ⟨.polynomial 39, [40, 37, 14], ⟨48, true, (34479/100000)⟩⟩, ⟨.polynomial 40, [40, 16, 30], ⟨15, true, (360461/1000000)⟩⟩, ⟨.polynomial 140, [41, 15, 13], ⟨59, true, (407221/1000000)⟩⟩, ⟨.polynomial 91, [40, 6, 28], ⟨89, true, (770159/1000000)⟩⟩, ⟨.polynomial 91, [41, 7, 30], ⟨689, false, (460187/1000000)⟩⟩, ⟨.polynomial 141, [27, 40, 22], ⟨235, true, (15659/40000)⟩⟩, ⟨.polynomial 142, [28, 11, 37], ⟨239, true, (107167/250000)⟩⟩]
def state119 : List Endpoint := [⟨239, true, (107167/250000)⟩, ⟨235, true, (15659/40000)⟩, ⟨689, false, (460187/1000000)⟩, ⟨89, true, (770159/1000000)⟩, ⟨59, true, (407221/1000000)⟩, ⟨15, true, (360461/1000000)⟩, ⟨48, true, (34479/100000)⟩, ⟨39, true, (556159/1000000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 132, [40, 39, 16], ⟨137, true, (325307/1000000)⟩⟩, ⟨.polynomial 93, [38, 20, 18], ⟨149, true, (161397/500000)⟩⟩, ⟨.polynomial 94, [32, 21, 37], ⟨469, true, (19039/50000)⟩⟩, ⟨.polynomial 139, [34, 21, 38], ⟨569, true, (30143/100000)⟩⟩, ⟨.polynomial 50, [19, 39, 38], ⟨689, true, (355639/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (360461/1000000)⟩⟩, ⟨.polynomial 52, [17], ⟨15, false, (110387/200000)⟩⟩, ⟨.polynomial 53, [33], ⟨134, false, (344091/500000)⟩⟩]
def state120 : List Endpoint := [⟨134, false, (344091/500000)⟩, ⟨15, false, (110387/200000)⟩, ⟨13, true, (360461/1000000)⟩, ⟨689, true, (355639/1000000)⟩, ⟨569, true, (30143/100000)⟩, ⟨469, true, (19039/50000)⟩, ⟨149, true, (161397/500000)⟩, ⟨137, true, (325307/1000000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 54, [31], ⟨135, false, (859661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 18, 56, 23, 14, 36, 35], ⟨156, true, (369847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [3, 46, 32, 56, 18, 37], ⟨357, true, (8531/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [2, 47, 10, 0, 5, 16], ⟨17, true, (87699/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [14, 46, 47, 27, 22, 15], ⟨79, true, (11049/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 47, 48, 28, 25, 41], ⟨279, true, (185261/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [16, 48, 49, 29, 10, 27], ⟨579, true, (49211/500000)⟩⟩]
def state121 : List Endpoint := [⟨579, true, (49211/500000)⟩, ⟨279, true, (185261/1000000)⟩, ⟨79, true, (11049/50000)⟩, ⟨17, true, (87699/500000)⟩, ⟨357, true, (8531/40000)⟩, ⟨156, true, (369847/1000000)⟩, ⟨135, false, (859661/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-556159/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-360461/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-34479/100000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-770159/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-407221/1000000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-15659/40000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-107167/250000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((344091/500000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((344091/500000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-161397/500000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-369847/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-49211/500000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-87699/500000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-20251/100000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-185261/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-80827/250000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-19039/50000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-11049/50000),[])]
def factor22 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-355639/1000000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-71421/100000),[])]
def factor33 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (556159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((556159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (360461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((360461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (34479/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((34479/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (770159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((770159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (407221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((407221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (15659/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((15659/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (107167/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((107167/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (344091/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((344091/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (155909/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((155909/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (161397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((161397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (369847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((369847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (49211/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((49211/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (87699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((87699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (20251/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((20251/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (185261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((185261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (80827/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((80827/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (19039/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((19039/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (11049/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((11049/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (355639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((355639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (71421/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((71421/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32199/250000),(148177/500000)), ((136857/1000000),(402847/1000000)), ((603033/1000000),(857171/1000000)), ((118173/250000),(194981/250000)), ((603033/1000000),(857171/1000000)), ((548817/1000000),(161667/200000)), ((48197/125000),(330641/500000)), ((13859/62500),(213073/500000)), ((40779/125000),(613053/1000000)), ((118901/200000),(859599/1000000)), ((110447/125000),1), ((32199/250000),(27397/62500)), ((136857/1000000),(390679/1000000)), ((898563/1000000),1)]

def box0 : Box := [((31/251),(34007/100000)), ((31/251),(253103/500000)), ((112561/200000),(220/251)), ((93659/200000),(220/251)), ((529671/1000000),(220/251)), ((534759/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(295991/500000)), ((232417/1000000),(161721/250000)), ((69039/125000),(220/251)), ((878681/1000000),1), ((31/251),(106341/200000)), ((31/251),(508989/1000000)), ((27927/31250),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(112561/200000)⟩, ⟨1,0,false,(465241/1000000)⟩, ⟨1,5,true,(534759/1000000)⟩, ⟨2,3,true,(93659/200000)⟩, ⟨2,11,false,(106341/200000)⟩, ⟨3,0,false,(34007/100000)⟩, ⟨3,10,true,(878681/1000000)⟩, ⟨3,13,true,(27927/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(34007/100000)), ((31/251),(447827/1000000)), ((112561/200000),(220/251)), ((93659/200000),(159127/200000)), ((147027/250000),(220/251)), ((534759/1000000),(823521/1000000)), ((152221/500000),(87991/125000)), ((43301/200000),(543293/1000000)), ((232417/1000000),(161721/250000)), ((69039/125000),(220/251)), ((878681/1000000),1), ((31/251),(106341/200000)), ((31/251),(102973/250000)), ((27927/31250),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(147027/250000)⟩, ⟨4,12,false,(102973/250000)⟩, ⟨5,1,false,(24251/50000)⟩, ⟨6,1,false,(447827/1000000)⟩, ⟨7,3,false,(201841/250000)⟩, ⟨8,3,false,(159127/200000)⟩, ⟨9,5,false,(823521/1000000)⟩, ⟨10,7,false,(543293/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(34007/100000)), ((31/251),(447827/1000000)), ((112561/200000),(220/251)), ((93659/200000),(159127/200000)), ((147027/250000),(220/251)), ((534759/1000000),(823521/1000000)), ((65203/200000),(341453/500000)), ((43301/200000),(543293/1000000)), ((154383/500000),(319841/500000)), ((146191/250000),(217323/250000)), ((878681/1000000),1), ((31/251),(106341/200000)), ((31/251),(102973/250000)), ((27927/31250),1)]
def cutGroup2 : List Cut := [⟨11,9,false,(217323/250000)⟩, ⟨12,8,true,(250563/1000000)⟩, ⟨13,8,true,(66839/250000)⟩, ⟨14,6,true,(65203/200000)⟩, ⟨15,8,true,(154383/500000)⟩, ⟨16,9,true,(146191/250000)⟩, ⟨17,8,false,(319841/500000)⟩, ⟨18,6,false,(341453/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(34007/100000)), ((31/251),(447827/1000000)), ((147027/250000),(430817/500000)), ((93659/200000),(159127/200000)), ((147027/250000),(430817/500000)), ((534759/1000000),(823521/1000000)), ((381969/1000000),(341453/500000)), ((43301/200000),(456157/1000000)), ((317113/1000000),(319841/500000)), ((146191/250000),(217323/250000)), ((878681/1000000),1), ((31/251),(106341/200000)), ((66427/500000),(102973/250000)), ((27927/31250),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(381969/1000000)⟩, ⟨20,7,false,(505301/1000000)⟩, ⟨21,8,true,(317113/1000000)⟩, ⟨22,7,false,(456157/1000000)⟩, ⟨23,2,true,(147027/250000)⟩, ⟨24,2,false,(430817/500000)⟩, ⟨25,4,false,(430817/500000)⟩, ⟨26,12,true,(66427/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12761/100000),(60863/200000)), ((133637/1000000),(447827/1000000)), ((147027/250000),(430817/500000)), ((93659/200000),(159127/200000)), ((147027/250000),(430817/500000)), ((109191/200000),(823521/1000000)), ((381969/1000000),(341453/500000)), ((43301/200000),(456157/1000000)), ((317113/1000000),(319841/500000)), ((146191/250000),(217323/250000)), ((880877/1000000),1), ((31/251),(90169/200000)), ((66427/500000),(102973/250000)), ((448039/500000),1)]
def cutGroup4 : List Cut := [⟨27,1,true,(66427/500000)⟩, ⟨28,0,true,(12761/100000)⟩, ⟨29,1,true,(133637/1000000)⟩, ⟨1,5,true,(109191/200000)⟩, ⟨2,11,false,(90169/200000)⟩, ⟨3,0,false,(60863/200000)⟩, ⟨3,10,true,(880877/1000000)⟩, ⟨3,13,true,(448039/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12761/100000),(60863/200000)), ((133637/1000000),(82141/200000)), ((147027/250000),(215189/250000)), ((93659/200000),(393897/500000)), ((599641/1000000),(430817/500000)), ((109191/200000),(823521/1000000)), ((381969/1000000),(341453/500000)), ((43301/200000),(456157/1000000)), ((317113/1000000),(319841/500000)), ((146191/250000),(217323/250000)), ((880877/1000000),1), ((127747/1000000),(90169/200000)), ((133637/1000000),(394847/1000000)), ((448039/500000),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(599641/1000000)⟩, ⟨4,12,false,(394847/1000000)⟩, ⟨30,12,true,(133637/1000000)⟩, ⟨31,11,true,(127747/1000000)⟩, ⟨6,1,false,(216483/500000)⟩, ⟨32,1,false,(82141/200000)⟩, ⟨33,2,false,(215189/250000)⟩, ⟨7,3,false,(393897/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12761/100000),(60863/200000)), ((133637/1000000),(82141/200000)), ((147027/250000),(215189/250000)), ((93659/200000),(391571/500000)), ((599641/1000000),(430817/500000)), ((109191/200000),(203379/250000)), ((381969/1000000),(166237/250000)), ((110331/500000),(456157/1000000)), ((159449/500000),(621503/1000000)), ((589277/1000000),(172961/200000)), ((880877/1000000),1), ((127747/1000000),(90169/200000)), ((133637/1000000),(394847/1000000)), ((448039/500000),1)]
def cutGroup6 : List Cut := [⟨8,3,false,(391571/500000)⟩, ⟨9,5,false,(203379/250000)⟩, ⟨11,9,false,(172961/200000)⟩, ⟨15,8,true,(159449/500000)⟩, ⟨16,9,true,(589277/1000000)⟩, ⟨17,8,false,(621503/1000000)⟩, ⟨34,7,true,(110331/500000)⟩, ⟨18,6,false,(166237/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63951/500000),(60863/200000)), ((133637/1000000),(82141/200000)), ((599641/1000000),(214517/250000)), ((93659/200000),(391571/500000)), ((599641/1000000),(215189/250000)), ((109191/200000),(203379/250000)), ((192427/500000),(166237/250000)), ((110331/500000),(430267/1000000)), ((40503/125000),(621503/1000000)), ((589277/1000000),(172961/200000)), ((880877/1000000),1), ((63951/500000),(90169/200000)), ((133637/1000000),(394847/1000000)), ((448039/500000),1)]
def cutGroup7 : List Cut := [⟨19,6,true,(192427/500000)⟩, ⟨21,8,true,(40503/125000)⟩, ⟨22,7,false,(430267/1000000)⟩, ⟨23,2,true,(599641/1000000)⟩, ⟨23,4,false,(215189/250000)⟩, ⟨35,0,true,(63951/500000)⟩, ⟨36,11,true,(63951/500000)⟩, ⟨24,2,false,(214517/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128733/1000000),(60863/200000)), ((135809/1000000),(82141/200000)), ((599641/1000000),(214517/250000)), ((118173/250000),(391571/500000)), ((599641/1000000),(214517/250000)), ((548817/1000000),(203379/250000)), ((192427/500000),(166237/250000)), ((110331/500000),(430267/1000000)), ((40503/125000),(621503/1000000)), ((589277/1000000),(172961/200000)), ((880877/1000000),1), ((63951/500000),(27397/62500)), ((33911/250000),(394847/1000000)), ((448039/500000),1)]
def cutGroup8 : List Cut := [⟨25,4,false,(214517/250000)⟩, ⟨26,12,true,(33911/250000)⟩, ⟨27,1,true,(33911/250000)⟩, ⟨28,0,true,(128733/1000000)⟩, ⟨29,1,true,(135809/1000000)⟩, ⟨1,5,true,(548817/1000000)⟩, ⟨2,3,true,(118173/250000)⟩, ⟨2,11,false,(27397/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128733/1000000),(148177/500000)), ((135809/1000000),(402847/1000000)), ((599641/1000000),(214517/250000)), ((118173/250000),(391571/500000)), ((603033/1000000),(214517/250000)), ((548817/1000000),(203379/250000)), ((192427/500000),(166237/250000)), ((110331/500000),(430267/1000000)), ((40503/125000),(621503/1000000)), ((589277/1000000),(172961/200000)), ((110447/125000),1), ((64381/500000),(27397/62500)), ((135809/1000000),(390679/1000000)), ((898563/1000000),1)]
def cutGroup9 : List Cut := [⟨3,0,false,(148177/500000)⟩, ⟨3,10,true,(110447/125000)⟩, ⟨3,13,true,(898563/1000000)⟩, ⟨4,4,true,(603033/1000000)⟩, ⟨4,12,false,(390679/1000000)⟩, ⟨30,12,true,(135809/1000000)⟩, ⟨31,11,true,(64381/500000)⟩, ⟨32,1,false,(402847/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128733/1000000),(148177/500000)), ((135809/1000000),(402847/1000000)), ((599641/1000000),(857881/1000000)), ((118173/250000),(194981/250000)), ((603033/1000000),(214517/250000)), ((548817/1000000),(161667/200000)), ((192427/500000),(166237/250000)), ((110331/500000),(430267/1000000)), ((40503/125000),(613053/1000000)), ((118901/200000),(859599/1000000)), ((110447/125000),1), ((64381/500000),(27397/62500)), ((135809/1000000),(390679/1000000)), ((898563/1000000),1)]
def cutGroup10 : List Cut := [⟨33,2,false,(857881/1000000)⟩, ⟨7,3,false,(48827/62500)⟩, ⟨8,3,false,(194981/250000)⟩, ⟨9,5,false,(161667/200000)⟩, ⟨11,9,false,(863731/1000000)⟩, ⟨37,9,false,(859599/1000000)⟩, ⟨16,9,true,(118901/200000)⟩, ⟨17,8,false,(613053/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((32199/250000),(148177/500000)), ((135809/1000000),(402847/1000000)), ((603033/1000000),(857881/1000000)), ((118173/250000),(194981/250000)), ((603033/1000000),(857881/1000000)), ((548817/1000000),(161667/200000)), ((48197/125000),(330641/500000)), ((13859/62500),(213073/500000)), ((40779/125000),(613053/1000000)), ((118901/200000),(859599/1000000)), ((110447/125000),1), ((64381/500000),(27397/62500)), ((135809/1000000),(390679/1000000)), ((898563/1000000),1)]
def cutGroup11 : List Cut := [⟨34,7,true,(13859/62500)⟩, ⟨18,6,false,(330641/500000)⟩, ⟨19,6,true,(48197/125000)⟩, ⟨21,8,true,(40779/125000)⟩, ⟨22,7,false,(213073/500000)⟩, ⟨23,2,true,(603033/1000000)⟩, ⟨23,4,false,(857881/1000000)⟩, ⟨35,0,true,(32199/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨36,11,true,(32199/250000)⟩, ⟨24,2,false,(857171/1000000)⟩, ⟨25,4,false,(857171/1000000)⟩, ⟨26,12,true,(136857/1000000)⟩, ⟨27,1,true,(136857/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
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
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  exact coordinate_bounds p hbox hs hstate121


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-25156730797/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-276475050111/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-169696079/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-90317640071/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-88193384041/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((34386757293/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-141746140111/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-75368151383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17756396971/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((251180819/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-193651573633/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-43152907161/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-55121980463/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-30659053663/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1591322161/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((150288065009/250000000000))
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

def seeds : List Endpoint := [⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨368, false, (133795309237/500000000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨359, false, (360157/500000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨349, false, (11883575791/15625000000)⟩, ⟨345, false, (396967/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨128, false, (757700236569/1000000000000)⟩, ⟨259, false, (360157/500000)⟩, ⟨258, false, (12548459311/15625000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨124, false, (804446755773/1000000000000)⟩, ⟨245, false, (10043520847/15625000000)⟩, ⟨235, false, (360157/500000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨48, false, (81391/125000)⟩, ⟨45, false, (82977920429/125000000000)⟩, ⟨39, false, (49818043523/62500000000)⟩, ⟨38, false, (209035283829/500000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨24, false, (49115872379/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (12507346053/100000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (200305180301/1000000000000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (122974636491/1000000000000)⟩, ⟨127, true, (17756396971/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (6135973653/15625000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4145202177/8000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (12167959211/125000000000)⟩, ⟨58, true, (250004075219/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (41328835597/100000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨39, true, (16148400771/40000000000)⟩, ⟨38, true, (3556282953/31250000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨34, true, (42022079571/125000000000)⟩, ⟨29, true, (122974636491/1000000000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨27, true, (21150582657/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3076540689/15625000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (615276384259/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((615276384259/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (811212820591/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((811212820591/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (3847387511/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((3847387511/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (4131481139/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((4131481139/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (9395565343/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((9395565343/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (133795309237/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((133795309237/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (150288065009/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((150288065009/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (585223041561/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((585223041561/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (360157/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((360157/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (857171/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((857171/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (11883575791/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((11883575791/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (396967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((396967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (863143/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((863143/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (757700236569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((757700236569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (360157/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((360157/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12548459311/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12548459311/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (863143/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((863143/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (804446755773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((804446755773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (10043520847/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10043520847/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (360157/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((360157/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (217801/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((217801/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (78442554757/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((78442554757/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (217801/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((217801/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (582481124169/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((582481124169/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (103017428141/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((103017428141/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (81391/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((81391/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (82977920429/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((82977920429/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (49818043523/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((49818043523/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (209035283829/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((209035283829/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (857171/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((857171/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (71085618047/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((71085618047/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (49115872379/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((49115872379/100000000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (12507346053/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-12507346053/100000000000))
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
    floor_seed hs (3,4,7) true (200305180301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-200305180301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (3868518861/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3868518861/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (142829/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-142829/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (122974636491/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-122974636491/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (17756396971/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17756396971/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (6135973653/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-6135973653/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4145202177/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4145202177/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (12167959211/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-12167959211/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (250004075219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-250004075219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (41328835597/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-41328835597/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (28914381953/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-28914381953/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (16148400771/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-16148400771/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (3556282953/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-3556282953/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (603033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-603033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (42022079571/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-42022079571/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (122974636491/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-122974636491/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3556282953/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3556282953/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (21150582657/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-21150582657/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (3076540689/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-3076540689/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 2 6 8 9
def clause : Clause := [[(-1,[268, 459]), (-1,[689, 245]), (1,[289, 456]), (-1,[269, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (-1,[379, 189]), (1,[389, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,5,6,7,8⟩
def clause : Clause := [[(-1,[569, 789]), (1,[579, 689]), (-1,[589, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [[(-1,[23, 167]), (1,[123, 67]), (-1,[13, 267]), (-1,[12, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨9,0,1,6,8⟩
def clause : Clause := [[(-1,[19, 689]), (-1,[69, 189]), (1,[89, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (1,[67]), (-1,[57]), (1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (-1,[36, 267]), (1,[67, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 4 6 2 3 7 8
def clause : Clause := [[(-1,[237, 468]), (-1,[378, 246]), (1,[278, 346]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.2
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 77, 36], ⟨18, true, (283343/1000000)⟩⟩, ⟨.polynomial 1, [71, 68, 49], ⟨245, true, (311073/1000000)⟩⟩, ⟨.polynomial 2, [61, 53, 43], ⟨349, true, (77261/200000)⟩⟩, ⟨.polynomial 3, [7, 54, 35], ⟨378, false, (415317/1000000)⟩⟩, ⟨.polynomial 4, [74, 70, 73, 71, 22], ⟨269, true, (17597/125000)⟩⟩, ⟨.polynomial 5, [79, 63, 78, 64, 1], ⟨234, true, (1677/15625)⟩⟩, ⟨.polynomial 6, [66, 58, 3, 61, 12], ⟨346, true, (134571/1000000)⟩⟩, ⟨.polynomial 7, [64, 59, 63, 62, 13], ⟨356, true, (6021/40000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (6021/40000)⟩, ⟨346, true, (134571/1000000)⟩, ⟨234, true, (1677/15625)⟩, ⟨269, true, (17597/125000)⟩, ⟨378, false, (415317/1000000)⟩, ⟨349, true, (77261/200000)⟩, ⟨245, true, (311073/1000000)⟩, ⟨18, true, (283343/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 53, 91, 54, 34], ⟨489, true, (96987/1000000)⟩⟩, ⟨.polynomial 9, [3, 0, 78, 67, 19], ⟨248, true, (98549/1000000)⟩⟩, ⟨.polynomial 10, [0, 55, 79, 56, 28], ⟨489, true, (28667/250000)⟩⟩, ⟨.polynomial 11, [71, 57, 69, 60, 22], ⟨148, true, (3573/20000)⟩⟩, ⟨.polynomial 12, [109, 4, 102, 79, 31], ⟨56, true, (119003/1000000)⟩⟩, ⟨.polynomial 13, [103, 53, 94, 70, 36], ⟨357, true, (103543/500000)⟩⟩, ⟨.polynomial 14, [69, 47, 66, 50, 19], ⟨169, true, (129287/1000000)⟩⟩, ⟨.polynomial 15, [108, 48, 92, 77, 35], ⟨268, true, (1727/15625)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (1727/15625)⟩, ⟨169, true, (129287/1000000)⟩, ⟨357, true, (103543/500000)⟩, ⟨56, true, (119003/1000000)⟩, ⟨148, true, (3573/20000)⟩, ⟨489, true, (28667/250000)⟩, ⟨248, true, (98549/1000000)⟩, ⟨489, true, (96987/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [103, 48, 92, 67, 20], ⟨79, true, (42443/250000)⟩⟩, ⟨.polynomial 17, [89, 49, 79, 68, 21], ⟨279, true, (37621/250000)⟩⟩, ⟨.polynomial 18, [87, 50, 0, 7, 30], ⟨479, true, (94767/1000000)⟩⟩, ⟨.polynomial 19, [51, 109, 69, 100, 70, 99, 40], ⟨378, true, (40963/200000)⟩⟩, ⟨.polynomial 20, [54, 106, 1, 7, 62, 101, 41], ⟨467, true, (12771/125000)⟩⟩, ⟨.polynomial 21, [53, 8, 54, 102, 55, 101, 42], ⟨678, true, (133083/1000000)⟩⟩, ⟨.polynomial 22, [20, 5, 67, 116, 91, 103, 36], ⟨47, true, (176573/1000000)⟩⟩, ⟨.polynomial 23, [59, 120, 100, 91, 22, 90, 38], ⟨16, true, (101087/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (101087/1000000)⟩, ⟨47, true, (176573/1000000)⟩, ⟨678, true, (133083/1000000)⟩, ⟨467, true, (12771/125000)⟩, ⟨378, true, (40963/200000)⟩, ⟨479, true, (94767/1000000)⟩, ⟨279, true, (37621/250000)⟩, ⟨79, true, (42443/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 90, 57, 121, 100, 91, 39], ⟨69, true, (181077/1000000)⟩⟩, ⟨.polynomial 25, [110, 75, 102, 22, 109, 77, 52], ⟨468, true, (3443/31250)⟩⟩, ⟨.polynomial 26, [108, 77, 66, 113, 107, 80, 34], ⟨17, true, (62083/500000)⟩⟩, ⟨.polynomial 27, [11, 72, 60, 25, 22, 73, 39], ⟨456, true, (127627/1000000)⟩⟩, ⟨.polynomial 28, [126, 66, 111, 95, 120, 0, 44], ⟨56, true, (2389/15625)⟩⟩, ⟨.polynomial 29, [127, 66, 98, 110, 121, 76, 53], ⟨257, true, (4947/40000)⟩⟩, ⟨.polynomial 30, [114, 65, 19, 3, 106, 74, 54], ⟨178, true, (63537/500000)⟩⟩, ⟨.polynomial 31, [124, 65, 107, 94, 123, 9, 43], ⟨67, true, (105997/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (105997/1000000)⟩, ⟨178, true, (63537/500000)⟩, ⟨257, true, (4947/40000)⟩, ⟨56, true, (2389/15625)⟩, ⟨456, true, (127627/1000000)⟩, ⟨17, true, (62083/500000)⟩, ⟨468, true, (3443/31250)⟩, ⟨69, true, (181077/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (105997/1000000)⟩, ⟨178, true, (63537/500000)⟩, ⟨257, true, (4947/40000)⟩, ⟨56, true, (2389/15625)⟩, ⟨456, true, (127627/1000000)⟩, ⟨17, true, (62083/500000)⟩, ⟨468, true, (3443/31250)⟩, ⟨69, true, (181077/1000000)⟩, ⟨16, true, (101087/1000000)⟩, ⟨47, true, (176573/1000000)⟩, ⟨678, true, (133083/1000000)⟩, ⟨467, true, (12771/125000)⟩, ⟨378, true, (40963/200000)⟩, ⟨479, true, (94767/1000000)⟩, ⟨279, true, (37621/250000)⟩, ⟨79, true, (42443/250000)⟩, ⟨268, true, (1727/15625)⟩, ⟨169, true, (129287/1000000)⟩, ⟨357, true, (103543/500000)⟩, ⟨148, true, (3573/20000)⟩, ⟨356, true, (6021/40000)⟩, ⟨346, true, (134571/1000000)⟩, ⟨269, true, (17597/125000)⟩, ⟨378, false, (415317/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨128, false, (757700236569/1000000000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨124, false, (804446755773/1000000000000)⟩, ⟨245, false, (10043520847/15625000000)⟩, ⟨235, false, (360157/500000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨48, false, (81391/125000)⟩, ⟨39, false, (49818043523/62500000000)⟩, ⟨38, false, (209035283829/500000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨24, false, (49115872379/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (122974636491/1000000000000)⟩, ⟨127, true, (17756396971/100000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4145202177/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (250004075219/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨38, true, (3556282953/31250000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨34, true, (42022079571/125000000000)⟩, ⟨29, true, (122974636491/1000000000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25, 27, 28, 32, 33, 34, 35, 36, 38, 39, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 83, 84, 85, 87, 89, 90, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 130, 131] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 50, 56, 71, 72, 11, 34], ⟨167, true, (20089/200000)⟩⟩, ⟨.polynomial 33, [87, 83, 7], ⟨48, true, (18511/62500)⟩⟩, ⟨.polynomial 34, [11, 17, 15], ⟨49, true, (55139/125000)⟩⟩, ⟨.polynomial 35, [88, 8, 58], ⟨15, true, (155083/500000)⟩⟩, ⟨.polynomial 36, [12, 86, 56], ⟨18, true, (287087/1000000)⟩⟩, ⟨.polynomial 37, [20, 43, 54], ⟨78, false, (38027/62500)⟩⟩, ⟨.polynomial 38, [86, 80, 26], ⟨235, true, (13461/40000)⟩⟩, ⟨.polynomial 39, [87, 29, 70], ⟨239, true, (40847/125000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (40847/125000)⟩, ⟨235, true, (13461/40000)⟩, ⟨78, false, (38027/62500)⟩, ⟨18, true, (287087/1000000)⟩, ⟨15, true, (155083/500000)⟩, ⟨49, true, (55139/125000)⟩, ⟨48, true, (18511/62500)⟩, ⟨167, true, (20089/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84, 82, 12], ⟨245, true, (313627/1000000)⟩⟩, ⟨.polynomial 41, [11, 82, 64], ⟨125, true, (197119/500000)⟩⟩, ⟨.polynomial 42, [12, 24, 63], ⟨259, true, (367159/1000000)⟩⟩, ⟨.polynomial 43, [82, 27, 21], ⟨278, true, (336611/1000000)⟩⟩, ⟨.polynomial 44, [26, 44, 61], ⟨278, false, (619659/1000000)⟩⟩, ⟨.polynomial 45, [31, 75, 66], ⟨359, true, (196543/500000)⟩⟩, ⟨.polynomial 46, [79, 78, 13], ⟨137, true, (57289/200000)⟩⟩, ⟨.polynomial 47, [80, 78, 32], ⟨139, true, (315287/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (315287/1000000)⟩, ⟨137, true, (57289/200000)⟩, ⟨359, true, (196543/500000)⟩, ⟨278, false, (619659/1000000)⟩, ⟨278, true, (336611/1000000)⟩, ⟨259, true, (367159/1000000)⟩, ⟨125, true, (197119/500000)⟩, ⟨245, true, (313627/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [28, 78, 65], ⟨389, true, (78163/200000)⟩⟩, ⟨.polynomial 49, [74, 30, 68], ⟨149, true, (280767/1000000)⟩⟩, ⟨.polynomial 50, [29, 31, 68], ⟨469, true, (57987/200000)⟩⟩, ⟨.polynomial 51, [20, 70, 68], ⟨189, true, (156537/500000)⟩⟩, ⟨.polynomial 52, [30, 70, 69], ⟨689, true, (319083/1000000)⟩⟩, ⟨.polynomial 53, [19, 69], ⟨248, true, (153977/1000000)⟩⟩, ⟨.polynomial 54, [3, 48], ⟨146, true, (153633/1000000)⟩⟩, ⟨.polynomial 55, [16, 59], ⟨234, true, (5003/40000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (5003/40000)⟩, ⟨146, true, (153633/1000000)⟩, ⟨248, true, (153977/1000000)⟩, ⟨689, true, (319083/1000000)⟩, ⟨189, true, (156537/500000)⟩, ⟨469, true, (57987/200000)⟩, ⟨149, true, (280767/1000000)⟩, ⟨389, true, (78163/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [20], ⟨13, true, (155083/500000)⟩⟩, ⟨.polynomial 57, [86], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 58, [92], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 48, 113, 116, 23, 93, 88], ⟨156, true, (339193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 49, 114, 117, 113, 46, 88], ⟨567, true, (4317/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 50, 115, 118, 34, 14, 86], ⟨167, true, (7763/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 50, 33, 119, 28, 97, 89], ⟨468, true, (128679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [74, 0, 113, 117, 114, 13, 11], ⟨169, true, (151251/1000000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (151251/1000000)⟩, ⟨468, true, (128679/1000000)⟩, ⟨167, true, (7763/62500)⟩, ⟨567, true, (4317/40000)⟩, ⟨156, true, (339193/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (155083/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 87, 37, 117, 123, 101, 100], ⟨347, true, (228101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 88, 38, 118, 31, 92, 52], ⟨478, true, (69557/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 87, 49, 119, 130, 25, 109], ⟨247, true, (349869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 88, 50, 120, 129, 109, 57], ⟨267, true, (1251/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [30, 46, 118, 36, 133, 115, 114], ⟨236, true, (12143/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [75, 16, 44, 119, 130, 107], ⟨268, true, (115763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 17, 45, 120, 125, 97, 96], ⟨456, true, (82419/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [76, 59, 113, 2, 134, 14, 35], ⟨16, true, (9853/62500)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (9853/62500)⟩, ⟨456, true, (82419/500000)⟩, ⟨268, true, (115763/1000000)⟩, ⟨236, true, (12143/100000)⟩, ⟨267, true, (1251/12500)⟩, ⟨247, true, (349869/1000000)⟩, ⟨478, true, (69557/500000)⟩, ⟨347, true, (228101/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (9853/62500)⟩, ⟨456, true, (82419/500000)⟩, ⟨268, true, (115763/1000000)⟩, ⟨236, true, (12143/100000)⟩, ⟨267, true, (1251/12500)⟩, ⟨247, true, (349869/1000000)⟩, ⟨478, true, (69557/500000)⟩, ⟨347, true, (228101/1000000)⟩, ⟨169, true, (151251/1000000)⟩, ⟨468, true, (128679/1000000)⟩, ⟨167, true, (7763/62500)⟩, ⟨567, true, (4317/40000)⟩, ⟨156, true, (339193/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (155083/500000)⟩, ⟨234, true, (5003/40000)⟩, ⟨146, true, (153633/1000000)⟩, ⟨248, true, (153977/1000000)⟩, ⟨689, true, (319083/1000000)⟩, ⟨189, true, (156537/500000)⟩, ⟨469, true, (57987/200000)⟩, ⟨389, true, (78163/200000)⟩, ⟨139, true, (315287/1000000)⟩, ⟨359, true, (196543/500000)⟩, ⟨278, false, (619659/1000000)⟩, ⟨278, true, (336611/1000000)⟩, ⟨259, true, (367159/1000000)⟩, ⟨125, true, (197119/500000)⟩, ⟨245, true, (313627/1000000)⟩, ⟨239, true, (40847/125000)⟩, ⟨18, true, (287087/1000000)⟩, ⟨49, true, (55139/125000)⟩, ⟨178, true, (63537/500000)⟩, ⟨257, true, (4947/40000)⟩, ⟨56, true, (2389/15625)⟩, ⟨678, true, (133083/1000000)⟩, ⟨479, true, (94767/1000000)⟩, ⟨279, true, (37621/250000)⟩, ⟨79, true, (42443/250000)⟩, ⟨356, true, (6021/40000)⟩, ⟨346, true, (134571/1000000)⟩, ⟨378, false, (415317/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨128, false, (757700236569/1000000000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨124, false, (804446755773/1000000000000)⟩, ⟨245, false, (10043520847/15625000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨39, false, (49818043523/62500000000)⟩, ⟨38, false, (209035283829/500000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨24, false, (49115872379/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨129, true, (122974636491/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4145202177/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (250004075219/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨38, true, (3556282953/31250000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨34, true, (42022079571/125000000000)⟩, ⟨29, true, (122974636491/1000000000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 35, 37, 41, 42, 43, 50, 53, 54, 55, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 135, 136, 137] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 1, 86, 88, 89, 28], ⟨126, true, (66003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [56, 2, 87, 89, 88, 28], ⟨269, true, (153531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 23, 0, 90, 92, 83, 24], ⟨368, true, (3909/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 40, 41, 8, 93, 84, 25], ⟨378, true, (213717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [56, 72, 6, 3, 9, 76, 10], ⟨467, true, (66281/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [30, 41, 7, 9, 106, 44, 96], ⟨69, true, (111971/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 25, 4, 8, 35, 80, 79], ⟨456, true, (1091/6250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [58, 73, 45, 33, 36, 81, 80], ⟨457, true, (116771/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (116771/1000000)⟩, ⟨456, true, (1091/6250)⟩, ⟨69, true, (111971/500000)⟩, ⟨467, true, (66281/500000)⟩, ⟨378, true, (213717/1000000)⟩, ⟨368, true, (3909/31250)⟩, ⟨269, true, (153531/1000000)⟩, ⟨126, true, (66003/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [22, 25, 87, 49, 113, 112, 111], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 21, 88, 49, 108, 24], ⟨36, true, (59947/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 18, 87, 89, 90, 34], ⟨356, true, (6727/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,3, true⟩, [58, 77, 87, 7, 73, 72], ⟨37, false, (76899/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 78, 88, 8, 27, 43, 105], ⟨17, true, (39151/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [60, 79, 89, 9, 111, 69], ⟨78, false, (292061/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [61, 80, 90, 10, 30, 32, 67], ⟨247, false, (138249/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [62, 81, 91, 11, 105, 66], ⟨278, false, (581771/1000000)⟩⟩]
def state10 : List Endpoint := [⟨278, false, (581771/1000000)⟩, ⟨247, false, (138249/250000)⟩, ⟨78, false, (292061/500000)⟩, ⟨17, true, (39151/250000)⟩, ⟨37, false, (76899/125000)⟩, ⟨356, true, (6727/40000)⟩, ⟨36, true, (59947/500000)⟩, ⟨26, true, (116991/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 82, 92, 12, 46, 100], ⟨279, true, (157873/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [64, 83, 93, 13, 40, 37], ⟨179, true, (48591/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 89, 90, 10, 118, 117, 33], ⟨37, true, (367589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 1, 56, 91, 115, 19, 13], ⟨67, true, (6553/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 2, 57, 92, 29, 88, 39], ⟨678, true, (143929/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [64, 87, 3, 54, 96, 95, 94], ⟨457, true, (60557/500000)⟩⟩, ⟨.polynomial 59, [2, 89], ⟨89, true, (73091/100000)⟩⟩, ⟨.polynomial 60, [27, 90], ⟨249, true, (69993/100000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (69993/100000)⟩, ⟨89, true, (73091/100000)⟩, ⟨457, true, (60557/500000)⟩, ⟨678, true, (143929/1000000)⟩, ⟨67, true, (6553/50000)⟩, ⟨37, true, (367589/1000000)⟩, ⟨179, true, (48591/500000)⟩, ⟨279, true, (157873/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨249, true, (69993/100000)⟩, ⟨89, true, (73091/100000)⟩, ⟨457, true, (60557/500000)⟩, ⟨678, true, (143929/1000000)⟩, ⟨67, true, (6553/50000)⟩, ⟨37, true, (367589/1000000)⟩, ⟨279, true, (157873/1000000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨247, false, (138249/250000)⟩, ⟨78, false, (292061/500000)⟩, ⟨17, true, (39151/250000)⟩, ⟨37, false, (76899/125000)⟩, ⟨356, true, (6727/40000)⟩, ⟨36, true, (59947/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨456, true, (1091/6250)⟩, ⟨69, true, (111971/500000)⟩, ⟨467, true, (66281/500000)⟩, ⟨378, true, (213717/1000000)⟩, ⟨368, true, (3909/31250)⟩, ⟨269, true, (153531/1000000)⟩, ⟨236, true, (12143/100000)⟩, ⟨267, true, (1251/12500)⟩, ⟨247, true, (349869/1000000)⟩, ⟨347, true, (228101/1000000)⟩, ⟨169, true, (151251/1000000)⟩, ⟨468, true, (128679/1000000)⟩, ⟨167, true, (7763/62500)⟩, ⟨567, true, (4317/40000)⟩, ⟨156, true, (339193/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (155083/500000)⟩, ⟨248, true, (153977/1000000)⟩, ⟨359, true, (196543/500000)⟩, ⟨49, true, (55139/125000)⟩, ⟨257, true, (4947/40000)⟩, ⟨56, true, (2389/15625)⟩, ⟨479, true, (94767/1000000)⟩, ⟨378, false, (415317/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨124, false, (804446755773/1000000000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨24, false, (49115872379/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨129, true, (122974636491/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (250004075219/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 48, 56, 58, 59, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 112, 114, 116, 117, 118, 119, 120, 121, 123, 126, 127, 129] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [22, 60], ⟨289, true, (69993/100000)⟩⟩, ⟨.polynomial 62, [71, 29], ⟨135, true, (28311/40000)⟩⟩, ⟨.polynomial 63, [16, 85, 79], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 64, [16, 19, 72], ⟨39, true, (109209/250000)⟩⟩, ⟨.polynomial 65, [87, 83, 30], ⟨48, true, (314679/1000000)⟩⟩, ⟨.polynomial 66, [87, 15, 69], ⟨15, true, (85651/250000)⟩⟩, ⟨.polynomial 67, [27, 28, 76], ⟨237, true, (31451/100000)⟩⟩, ⟨.polynomial 68, [28, 27, 76], ⟨239, true, (367961/1000000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (367961/1000000)⟩, ⟨237, true, (31451/100000)⟩, ⟨15, true, (85651/250000)⟩, ⟨48, true, (314679/1000000)⟩, ⟨39, true, (109209/250000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (28311/40000)⟩, ⟨289, true, (69993/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [85, 84, 23], ⟨245, true, (4507/12500)⟩⟩, ⟨.polynomial 69, [45, 15, 71], ⟨259, true, (93637/250000)⟩⟩, ⟨.polynomial 2, [34, 78, 48], ⟨349, true, (103967/250000)⟩⟩, ⟨.polynomial 70, [82, 81, 38], ⟨137, true, (4847/15625)⟩⟩, ⟨.polynomial 71, [83, 31, 73], ⟨138, true, (19443/62500)⟩⟩, ⟨.polynomial 72, [84, 82, 38], ⟨139, true, (337251/1000000)⟩⟩, ⟨.polynomial 3, [32, 82, 73], ⟨389, true, (399717/1000000)⟩⟩, ⟨.polynomial 73, [17, 80, 79], ⟨145, true, (153557/500000)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (153557/500000)⟩, ⟨389, true, (399717/1000000)⟩, ⟨139, true, (337251/1000000)⟩, ⟨138, true, (19443/62500)⟩, ⟨137, true, (4847/15625)⟩, ⟨349, true, (103967/250000)⟩, ⟨259, true, (93637/250000)⟩, ⟨245, true, (4507/12500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [33, 54, 76], ⟨469, true, (320329/1000000)⟩⟩, ⟨.polynomial 75, [20, 77, 76], ⟨689, true, (329929/1000000)⟩⟩, ⟨.polynomial 76, [15, 93, 105, 18, 68], ⟨29, true, (63617/500000)⟩⟩, ⟨.polynomial 77, [97, 19, 11, 52, 67], ⟨234, true, (28211/200000)⟩⟩, ⟨.polynomial 78, [105, 91, 52, 32, 67], ⟨36, true, (3157/25000)⟩⟩, ⟨.polynomial 79, [95, 8, 93, 19, 52], ⟨358, true, (3823/25000)⟩⟩, ⟨.polynomial 7, [20, 91, 56, 93, 67], ⟨356, true, (85153/500000)⟩⟩, ⟨.polynomial 11, [96, 90, 95, 7, 53], ⟨148, true, (15019/62500)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (15019/62500)⟩, ⟨356, true, (85153/500000)⟩, ⟨358, true, (3823/25000)⟩, ⟨36, true, (3157/25000)⟩, ⟨234, true, (28211/200000)⟩, ⟨29, true, (63617/500000)⟩, ⟨689, true, (329929/1000000)⟩, ⟨469, true, (320329/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [96, 90, 13, 91, 54], ⟨489, true, (30931/200000)⟩⟩, ⟨.polynomial 13, [110, 89, 107, 23, 79], ⟨357, true, (41857/200000)⟩⟩, ⟨.polynomial 81, [4, 92, 60, 93, 56], ⟨589, true, (165943/1000000)⟩⟩, ⟨.polynomial 82, [59, 56, 21, 98, 74], ⟨16, true, (159907/1000000)⟩⟩, ⟨.polynomial 83, [60, 92, 22, 16, 75], ⟨17, true, (157639/1000000)⟩⟩, ⟨.polynomial 84, [17, 5, 16, 94, 60], ⟨178, true, (35879/250000)⟩⟩, ⟨.polynomial 85, [18, 89, 98, 0, 69], ⟨179, true, (127/1250)⟩⟩, ⟨.polynomial 86, [117, 16, 32, 109, 79], ⟨38, true, (131453/1000000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (131453/1000000)⟩, ⟨179, true, (127/1250)⟩, ⟨178, true, (35879/250000)⟩, ⟨17, true, (157639/1000000)⟩, ⟨16, true, (159907/1000000)⟩, ⟨589, true, (165943/1000000)⟩, ⟨357, true, (41857/200000)⟩, ⟨489, true, (30931/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [118, 14, 111, 31, 83], ⟨268, true, (117813/1000000)⟩⟩, ⟨.polynomial 87, [28, 15, 112, 8, 84], ⟨468, true, (135679/1000000)⟩⟩, ⟨.polynomial 16, [30, 93, 35, 102, 78], ⟨79, true, (45151/250000)⟩⟩, ⟨.polynomial 17, [27, 94, 34, 103, 79], ⟨279, true, (4129/25000)⟩⟩, ⟨.polynomial 18, [36, 95, 0, 11, 84], ⟨479, true, (105007/1000000)⟩⟩, ⟨.polynomial 19, [96, 122, 22, 119, 105, 118, 89], ⟨378, true, (44541/200000)⟩⟩, ⟨.polynomial 21, [97, 75, 20, 120, 98, 119, 90], ⟨678, true, (145653/1000000)⟩⟩, ⟨.polynomial 88, [113, 10, 23, 44, 112, 121, 86], ⟨47, true, (105217/500000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (105217/500000)⟩, ⟨678, true, (145653/1000000)⟩, ⟨378, true, (44541/200000)⟩, ⟨479, true, (105007/1000000)⟩, ⟨279, true, (4129/25000)⟩, ⟨79, true, (45151/250000)⟩, ⟨468, true, (135679/1000000)⟩, ⟨268, true, (117813/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [62, 41, 100, 126, 4, 119, 49], ⟨269, true, (42411/250000)⟩⟩, ⟨.polynomial 90, [39, 55, 35, 62, 73, 117, 97], ⟨126, true, (178787/1000000)⟩⟩, ⟨.polynomial 91, [126, 113, 57, 74, 125, 40, 73], ⟨56, true, (203683/1000000)⟩⟩, ⟨.polynomial 92, [126, 29, 26, 75, 78, 114, 74], ⟨69, true, (238201/1000000)⟩⟩, ⟨.polynomial 93, [77, 113, 19, 65, 44, 63, 92], ⟨346, true, (69891/500000)⟩⟩, ⟨.polynomial 94, [43, 128, 39, 0, 77, 60, 101], ⟨146, true, (7833/40000)⟩⟩, ⟨.polynomial 29, [43, 108, 46, 128, 27, 48, 101], ⟨257, true, (4121/31250)⟩⟩, ⟨.polynomial 95, [114, 35, 25, 112, 119, 111, 77], ⟨178, true, (169019/1000000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (169019/1000000)⟩, ⟨257, true, (4121/31250)⟩, ⟨146, true, (7833/40000)⟩, ⟨346, true, (69891/500000)⟩, ⟨69, true, (238201/1000000)⟩, ⟨56, true, (203683/1000000)⟩, ⟨126, true, (178787/1000000)⟩, ⟨269, true, (42411/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨178, true, (169019/1000000)⟩, ⟨257, true, (4121/31250)⟩, ⟨146, true, (7833/40000)⟩, ⟨346, true, (69891/500000)⟩, ⟨69, true, (238201/1000000)⟩, ⟨56, true, (203683/1000000)⟩, ⟨126, true, (178787/1000000)⟩, ⟨269, true, (42411/250000)⟩, ⟨47, true, (105217/500000)⟩, ⟨678, true, (145653/1000000)⟩, ⟨378, true, (44541/200000)⟩, ⟨479, true, (105007/1000000)⟩, ⟨279, true, (4129/25000)⟩, ⟨79, true, (45151/250000)⟩, ⟨468, true, (135679/1000000)⟩, ⟨268, true, (117813/1000000)⟩, ⟨38, true, (131453/1000000)⟩, ⟨179, true, (127/1250)⟩, ⟨17, true, (157639/1000000)⟩, ⟨16, true, (159907/1000000)⟩, ⟨589, true, (165943/1000000)⟩, ⟨357, true, (41857/200000)⟩, ⟨489, true, (30931/200000)⟩, ⟨148, true, (15019/62500)⟩, ⟨356, true, (85153/500000)⟩, ⟨36, true, (3157/25000)⟩, ⟨234, true, (28211/200000)⟩, ⟨29, true, (63617/500000)⟩, ⟨689, true, (329929/1000000)⟩, ⟨145, true, (153557/500000)⟩, ⟨389, true, (399717/1000000)⟩, ⟨139, true, (337251/1000000)⟩, ⟨137, true, (4847/15625)⟩, ⟨259, true, (93637/250000)⟩, ⟨245, true, (4507/12500)⟩, ⟨237, true, (31451/100000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (28311/40000)⟩, ⟨289, true, (69993/100000)⟩, ⟨249, true, (69993/100000)⟩, ⟨89, true, (73091/100000)⟩, ⟨457, true, (60557/500000)⟩, ⟨67, true, (6553/50000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨247, false, (138249/250000)⟩, ⟨78, false, (292061/500000)⟩, ⟨37, false, (76899/125000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨456, true, (1091/6250)⟩, ⟨467, true, (66281/500000)⟩, ⟨236, true, (12143/100000)⟩, ⟨267, true, (1251/12500)⟩, ⟨247, true, (349869/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨24, false, (49115872379/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 36, 38, 39, 41, 45, 46, 47, 48, 49, 50, 52, 55, 56, 57, 59, 62, 63, 65, 69, 70, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 96, [34, 28, 78, 15, 33, 14, 62], ⟨568, true, (20939/100000)⟩⟩, ⟨.polynomial 97, [27, 72, 53, 31, 36, 23, 62], ⟨347, true, (233573/1000000)⟩⟩, ⟨.polynomial 98, [27, 95, 5], ⟨34, true, (179531/500000)⟩⟩, ⟨.polynomial 99, [28, 7, 84], ⟨39, true, (457481/1000000)⟩⟩, ⟨.polynomial 33, [97, 94, 18], ⟨48, true, (321679/1000000)⟩⟩, ⟨.polynomial 35, [97, 23, 81], ⟨15, true, (343639/1000000)⟩⟩, ⟨.polynomial 100, [11, 96, 5], ⟨58, true, (506073/1000000)⟩⟩, ⟨.polynomial 36, [26, 97, 80], ⟨18, true, (345907/1000000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (345907/1000000)⟩, ⟨58, true, (506073/1000000)⟩, ⟨15, true, (343639/1000000)⟩, ⟨48, true, (321679/1000000)⟩, ⟨39, true, (457481/1000000)⟩, ⟨34, true, (179531/500000)⟩, ⟨347, true, (233573/1000000)⟩, ⟨568, true, (20939/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [50, 98, 17], ⟨78, true, (369713/1000000)⟩⟩, ⟨.polynomial 39, [59, 16, 90], ⟨239, true, (192037/500000)⟩⟩, ⟨.polynomial 43, [61, 25, 19], ⟨278, true, (181773/500000)⟩⟩, ⟨.polynomial 102, [9, 91, 22], ⟨349, true, (21579/50000)⟩⟩, ⟨.polynomial 45, [33, 92, 86], ⟨359, true, (79057/200000)⟩⟩, ⟨.polynomial 48, [23, 93, 84], ⟨389, true, (81741/200000)⟩⟩, ⟨.polynomial 49, [91, 25, 31], ⟨149, true, (299607/1000000)⟩⟩, ⟨.polynomial 50, [64, 26, 87], ⟨469, true, (330569/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (330569/1000000)⟩, ⟨149, true, (299607/1000000)⟩, ⟨389, true, (81741/200000)⟩, ⟨359, true, (79057/200000)⟩, ⟨349, true, (21579/50000)⟩, ⟨278, true, (181773/500000)⟩, ⟨239, true, (192037/500000)⟩, ⟨78, true, (369713/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [16, 33, 87], ⟨189, true, (363619/1000000)⟩⟩, ⟨.polynomial 52, [26, 89, 88], ⟨689, true, (331653/1000000)⟩⟩, ⟨.polynomial 53, [13, 88], ⟨248, true, (33447/200000)⟩⟩, ⟨.polynomial 103, [54, 63], ⟨234, true, (144497/1000000)⟩⟩, ⟨.polynomial 56, [14], ⟨13, true, (343639/1000000)⟩⟩, ⟨.polynomial 57, [50], ⟨134, false, (346443/500000)⟩⟩, ⟨.polynomial 58, [59], ⟨345, false, (11689/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [92, 26, 116, 48, 17, 60, 52], ⟨156, true, (366713/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (366713/1000000)⟩, ⟨345, false, (11689/40000)⟩, ⟨134, false, (346443/500000)⟩, ⟨13, true, (343639/1000000)⟩, ⟨234, true, (144497/1000000)⟩, ⟨248, true, (33447/200000)⟩, ⟨689, true, (331653/1000000)⟩, ⟨189, true, (363619/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [93, 27, 117, 49, 116, 45, 65], ⟨567, true, (113207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [94, 28, 118, 50, 43, 57, 102], ⟨167, true, (134127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [95, 29, 119, 51, 117, 57, 11], ⟨169, true, (161657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [93, 103, 45, 119, 74, 114, 33], ⟨267, true, (110527/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [94, 104, 46, 120, 23, 107, 51], ⟨478, true, (15303/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [93, 103, 42, 121, 65, 63, 68], ⟨247, true, (23649/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [94, 104, 43, 122, 123, 78, 14], ⟨467, true, (151679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [76, 40, 121, 73, 129, 66, 120], ⟨236, true, (128267/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (128267/1000000)⟩, ⟨467, true, (151679/1000000)⟩, ⟨247, true, (23649/62500)⟩, ⟨478, true, (15303/100000)⟩, ⟨267, true, (110527/1000000)⟩, ⟨169, true, (161657/1000000)⟩, ⟨167, true, (134127/1000000)⟩, ⟨567, true, (113207/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [95, 14, 36, 122, 95], ⟨69, false, (446551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [96, 15, 37, 123, 129, 71], ⟨268, true, (59019/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [97, 16, 38, 124, 29, 56], ⟨468, true, (138967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [98, 17, 39, 125, 28, 55], ⟨568, true, (210367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [99, 107, 49, 27, 15, 95, 94], ⟨137, false, (99399/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [99, 21, 44, 125, 126, 121, 23], ⟨368, true, (25403/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [100, 49, 50, 8, 127, 122, 24], ⟨378, true, (115699/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [82, 48, 5, 11, 66, 52, 79], ⟨69, true, (252751/1000000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (252751/1000000)⟩, ⟨378, true, (115699/500000)⟩, ⟨368, true, (25403/200000)⟩, ⟨137, false, (99399/200000)⟩, ⟨568, true, (210367/1000000)⟩, ⟨468, true, (138967/1000000)⟩, ⟨268, true, (59019/500000)⟩, ⟨69, false, (446551/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨69, true, (252751/1000000)⟩, ⟨378, true, (115699/500000)⟩, ⟨368, true, (25403/200000)⟩, ⟨137, false, (99399/200000)⟩, ⟨568, true, (210367/1000000)⟩, ⟨468, true, (138967/1000000)⟩, ⟨268, true, (59019/500000)⟩, ⟨69, false, (446551/1000000)⟩, ⟨236, true, (128267/1000000)⟩, ⟨467, true, (151679/1000000)⟩, ⟨247, true, (23649/62500)⟩, ⟨478, true, (15303/100000)⟩, ⟨267, true, (110527/1000000)⟩, ⟨169, true, (161657/1000000)⟩, ⟨167, true, (134127/1000000)⟩, ⟨567, true, (113207/1000000)⟩, ⟨156, true, (366713/1000000)⟩, ⟨345, false, (11689/40000)⟩, ⟨134, false, (346443/500000)⟩, ⟨13, true, (343639/1000000)⟩, ⟨234, true, (144497/1000000)⟩, ⟨248, true, (33447/200000)⟩, ⟨689, true, (331653/1000000)⟩, ⟨189, true, (363619/1000000)⟩, ⟨359, true, (79057/200000)⟩, ⟨349, true, (21579/50000)⟩, ⟨278, true, (181773/500000)⟩, ⟨239, true, (192037/500000)⟩, ⟨18, true, (345907/1000000)⟩, ⟨15, true, (343639/1000000)⟩, ⟨48, true, (321679/1000000)⟩, ⟨39, true, (457481/1000000)⟩, ⟨34, true, (179531/500000)⟩, ⟨178, true, (169019/1000000)⟩, ⟨257, true, (4121/31250)⟩, ⟨146, true, (7833/40000)⟩, ⟨346, true, (69891/500000)⟩, ⟨56, true, (203683/1000000)⟩, ⟨269, true, (42411/250000)⟩, ⟨47, true, (105217/500000)⟩, ⟨479, true, (105007/1000000)⟩, ⟨279, true, (4129/25000)⟩, ⟨38, true, (131453/1000000)⟩, ⟨357, true, (41857/200000)⟩, ⟨356, true, (85153/500000)⟩, ⟨145, true, (153557/500000)⟩, ⟨139, true, (337251/1000000)⟩, ⟨245, true, (4507/12500)⟩, ⟨24, true, (302991/1000000)⟩, ⟨289, true, (69993/100000)⟩, ⟨89, true, (73091/100000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 32, 34, 35, 36, 37, 40, 41, 42, 43, 45, 47, 48, 51, 52, 56, 61, 64, 69, 71, 74, 76, 78, 80, 83, 86, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 22, 38, 6, 47, 78, 77], ⟨456, true, (97903/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 71, 42, 27, 48, 79, 78], ⟨457, true, (30457/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 37, 84, 38, 99, 50, 98], ⟨26, true, (24237/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [63, 19, 85, 47, 97, 22], ⟨36, true, (66851/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [64, 20, 86, 48, 23, 33], ⟨16, true, (92149/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 75, 84, 6, 24, 33, 95], ⟨17, true, (85439/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [63, 76, 85, 7, 48, 69], ⟨78, false, (36337/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [64, 77, 86, 8, 38, 57], ⟨79, true, (183797/1000000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (183797/1000000)⟩, ⟨78, false, (36337/62500)⟩, ⟨17, true, (85439/500000)⟩, ⟨16, true, (92149/500000)⟩, ⟨36, true, (66851/500000)⟩, ⟨26, true, (24237/200000)⟩, ⟨457, true, (30457/250000)⟩, ⟨456, true, (97903/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [65, 78, 87, 9, 28, 29, 70], ⟨247, false, (273971/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 79, 88, 10, 36, 58], ⟨279, true, (41913/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [67, 80, 89, 11, 56, 33], ⟨179, true, (108397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 86, 87, 9, 43, 105, 30], ⟨37, true, (49141/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 1, 52, 88, 104, 7, 12], ⟨67, true, (71913/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 2, 53, 89, 43, 41, 63], ⟨78, true, (81221/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 3, 54, 90, 19, 86, 36], ⟨678, true, (14951/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [68, 85, 4, 48, 60, 93, 92], ⟨457, true, (125363/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (125363/1000000)⟩, ⟨678, true, (14951/100000)⟩, ⟨78, true, (81221/200000)⟩, ⟨67, true, (71913/500000)⟩, ⟨37, true, (49141/125000)⟩, ⟨179, true, (108397/1000000)⟩, ⟨279, true, (41913/250000)⟩, ⟨247, false, (273971/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [3, 87], ⟨89, true, (185919/250000)⟩⟩, ⟨.polynomial 60, [29, 88], ⟨249, true, (710377/1000000)⟩⟩, ⟨.polynomial 61, [30, 89], ⟨289, true, (710377/1000000)⟩⟩, ⟨.polynomial 62, [100, 34], ⟨135, true, (713057/1000000)⟩⟩, ⟨.polynomial 63, [17, 112, 107], ⟨24, true, (61437/200000)⟩⟩, ⟨.polynomial 64, [17, 21, 101], ⟨39, true, (479453/1000000)⟩⟩, ⟨.polynomial 65, [114, 111, 27], ⟨48, true, (324967/1000000)⟩⟩, ⟨.polynomial 104, [62, 15, 63], ⟨49, true, (249619/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (249619/500000)⟩, ⟨48, true, (324967/1000000)⟩, ⟨39, true, (479453/1000000)⟩, ⟨24, true, (61437/200000)⟩, ⟨135, true, (713057/1000000)⟩, ⟨289, true, (710377/1000000)⟩, ⟨249, true, (710377/1000000)⟩, ⟨89, true, (185919/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [115, 18, 99], ⟨15, true, (178439/500000)⟩⟩, ⟨.polynomial 105, [62, 114, 29], ⟨58, true, (10141/20000)⟩⟩, ⟨.polynomial 67, [34, 38, 107], ⟨237, true, (165897/500000)⟩⟩, ⟨.polynomial 68, [35, 65, 107], ⟨239, true, (390911/1000000)⟩⟩, ⟨.polynomial 1, [115, 114, 27], ⟨245, true, (190903/500000)⟩⟩, ⟨.polynomial 69, [63, 19, 102], ⟨259, true, (98131/250000)⟩⟩, ⟨.polynomial 70, [112, 111, 44], ⟨137, true, (320127/1000000)⟩⟩, ⟨.polynomial 71, [113, 33, 103], ⟨138, true, (62603/200000)⟩⟩]
def state26 : List Endpoint := [⟨138, true, (62603/200000)⟩, ⟨137, true, (320127/1000000)⟩, ⟨259, true, (98131/250000)⟩, ⟨245, true, (190903/500000)⟩, ⟨239, true, (390911/1000000)⟩, ⟨237, true, (165897/500000)⟩, ⟨58, true, (10141/20000)⟩, ⟨15, true, (178439/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨138, true, (62603/200000)⟩, ⟨137, true, (320127/1000000)⟩, ⟨259, true, (98131/250000)⟩, ⟨245, true, (190903/500000)⟩, ⟨239, true, (390911/1000000)⟩, ⟨237, true, (165897/500000)⟩, ⟨58, true, (10141/20000)⟩, ⟨15, true, (178439/500000)⟩, ⟨49, true, (249619/500000)⟩, ⟨48, true, (324967/1000000)⟩, ⟨39, true, (479453/1000000)⟩, ⟨24, true, (61437/200000)⟩, ⟨135, true, (713057/1000000)⟩, ⟨289, true, (710377/1000000)⟩, ⟨249, true, (710377/1000000)⟩, ⟨89, true, (185919/250000)⟩, ⟨457, true, (125363/1000000)⟩, ⟨678, true, (14951/100000)⟩, ⟨78, true, (81221/200000)⟩, ⟨37, true, (49141/125000)⟩, ⟨179, true, (108397/1000000)⟩, ⟨279, true, (41913/250000)⟩, ⟨247, false, (273971/500000)⟩, ⟨78, false, (36337/62500)⟩, ⟨17, true, (85439/500000)⟩, ⟨26, true, (24237/200000)⟩, ⟨456, true, (97903/500000)⟩, ⟨378, true, (115699/500000)⟩, ⟨368, true, (25403/200000)⟩, ⟨137, false, (99399/200000)⟩, ⟨69, false, (446551/1000000)⟩, ⟨236, true, (128267/1000000)⟩, ⟨467, true, (151679/1000000)⟩, ⟨247, true, (23649/62500)⟩, ⟨478, true, (15303/100000)⟩, ⟨267, true, (110527/1000000)⟩, ⟨169, true, (161657/1000000)⟩, ⟨156, true, (366713/1000000)⟩, ⟨345, false, (11689/40000)⟩, ⟨134, false, (346443/500000)⟩, ⟨13, true, (343639/1000000)⟩, ⟨248, true, (33447/200000)⟩, ⟨359, true, (79057/200000)⟩, ⟨349, true, (21579/50000)⟩, ⟨178, true, (169019/1000000)⟩, ⟨56, true, (203683/1000000)⟩, ⟨479, true, (105007/1000000)⟩, ⟨357, true, (41857/200000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨135, false, (857171/1000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨345, true, (142829/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 29, 31, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 53, 56, 57, 65, 69, 72, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [79, 77, 36], ⟨139, true, (347657/1000000)⟩⟩, ⟨.polynomial 3, [28, 77, 68], ⟨389, true, (208699/500000)⟩⟩, ⟨.polynomial 73, [18, 75, 74], ⟨145, true, (311363/1000000)⟩⟩, ⟨.polynomial 74, [35, 49, 71], ⟨469, true, (174843/500000)⟩⟩, ⟨.polynomial 106, [48, 24, 71], ⟨189, true, (23151/62500)⟩⟩, ⟨.polynomial 75, [22, 73, 72], ⟨689, true, (33551/100000)⟩⟩, ⟨.polynomial 107, [11, 47, 91, 39, 54], ⟨234, true, (19483/125000)⟩⟩, ⟨.polynomial 108, [91, 28, 21, 42, 29], ⟨269, true, (171747/1000000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (171747/1000000)⟩, ⟨234, true, (19483/125000)⟩, ⟨689, true, (33551/100000)⟩, ⟨189, true, (23151/62500)⟩, ⟨469, true, (174843/500000)⟩, ⟨145, true, (311363/1000000)⟩, ⟨389, true, (208699/500000)⟩, ⟨139, true, (347657/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 109, [48, 86, 27, 87, 37], ⟨36, true, (137867/1000000)⟩⟩, ⟨.polynomial 79, [91, 9, 89, 21, 48], ⟨358, true, (160231/1000000)⟩⟩, ⟨.polynomial 110, [22, 88, 57, 89, 39], ⟨356, true, (10787/62500)⟩⟩, ⟨.polynomial 111, [4, 86, 14, 91, 49], ⟨248, true, (21389/125000)⟩⟩, ⟨.polynomial 80, [92, 86, 55, 87, 50], ⟨489, true, (83473/500000)⟩⟩, ⟨.polynomial 13, [104, 85, 101, 25, 76], ⟨357, true, (210129/1000000)⟩⟩, ⟨.polynomial 112, [26, 89, 4, 11, 65], ⟨345, true, (143247/1000000)⟩⟩, ⟨.polynomial 81, [5, 89, 57, 90, 53], ⟨589, true, (176791/1000000)⟩⟩]
def state28 : List Endpoint := [⟨589, true, (176791/1000000)⟩, ⟨345, true, (143247/1000000)⟩, ⟨357, true, (210129/1000000)⟩, ⟨489, true, (83473/500000)⟩, ⟨248, true, (21389/125000)⟩, ⟨356, true, (10787/62500)⟩, ⟨358, true, (160231/1000000)⟩, ⟨36, true, (137867/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 82, [56, 53, 23, 95, 73], ⟨16, true, (92867/500000)⟩⟩, ⟨.polynomial 113, [42, 11, 103, 9, 47], ⟨268, true, (126819/1000000)⟩⟩, ⟨.polynomial 86, [110, 16, 33, 103, 76], ⟨38, true, (135159/1000000)⟩⟩, ⟨.polynomial 87, [28, 13, 105, 6, 79], ⟨468, true, (142969/1000000)⟩⟩, ⟨.polynomial 16, [30, 87, 35, 96, 74], ⟨79, true, (18917/100000)⟩⟩, ⟨.polynomial 17, [25, 88, 34, 97, 75], ⟨279, true, (85163/500000)⟩⟩, ⟨.polynomial 18, [36, 89, 0, 9, 80], ⟨479, true, (109483/1000000)⟩⟩, ⟨.polynomial 114, [22, 90, 99, 18, 77], ⟨179, true, (111057/1000000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (111057/1000000)⟩, ⟨479, true, (109483/1000000)⟩, ⟨279, true, (85163/500000)⟩, ⟨79, true, (18917/100000)⟩, ⟨468, true, (142969/1000000)⟩, ⟨38, true, (135159/1000000)⟩, ⟨268, true, (126819/1000000)⟩, ⟨16, true, (92867/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [91, 69, 18, 112, 92, 30, 85], ⟨678, true, (3101/20000)⟩⟩, ⟨.polynomial 88, [10, 49, 22, 44, 106, 113, 82], ⟨47, true, (223823/1000000)⟩⟩, ⟨.polynomial 89, [61, 41, 94, 118, 4, 112, 49], ⟨269, true, (186827/1000000)⟩⟩, ⟨.polynomial 90, [39, 52, 34, 58, 67, 110, 92], ⟨126, true, (191497/1000000)⟩⟩, ⟨.polynomial 91, [118, 107, 54, 68, 117, 40, 67], ⟨56, true, (231627/1000000)⟩⟩, ⟨.polynomial 115, [118, 30, 61, 69, 3, 108, 68], ⟨67, true, (29647/200000)⟩⟩, ⟨.polynomial 92, [119, 29, 26, 70, 38, 109, 69], ⟨69, true, (287099/1000000)⟩⟩, ⟨.polynomial 93, [19, 108, 18, 62, 45, 59, 89], ⟨346, true, (7389/50000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (7389/50000)⟩, ⟨69, true, (287099/1000000)⟩, ⟨67, true, (29647/200000)⟩, ⟨56, true, (231627/1000000)⟩, ⟨126, true, (191497/1000000)⟩, ⟨269, true, (186827/1000000)⟩, ⟨47, true, (223823/1000000)⟩, ⟨678, true, (3101/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨346, true, (7389/50000)⟩, ⟨69, true, (287099/1000000)⟩, ⟨67, true, (29647/200000)⟩, ⟨56, true, (231627/1000000)⟩, ⟨126, true, (191497/1000000)⟩, ⟨269, true, (186827/1000000)⟩, ⟨47, true, (223823/1000000)⟩, ⟨678, true, (3101/20000)⟩, ⟨179, true, (111057/1000000)⟩, ⟨479, true, (109483/1000000)⟩, ⟨279, true, (85163/500000)⟩, ⟨79, true, (18917/100000)⟩, ⟨468, true, (142969/1000000)⟩, ⟨38, true, (135159/1000000)⟩, ⟨268, true, (126819/1000000)⟩, ⟨16, true, (92867/500000)⟩, ⟨589, true, (176791/1000000)⟩, ⟨345, true, (143247/1000000)⟩, ⟨357, true, (210129/1000000)⟩, ⟨248, true, (21389/125000)⟩, ⟨356, true, (10787/62500)⟩, ⟨358, true, (160231/1000000)⟩, ⟨36, true, (137867/1000000)⟩, ⟨689, true, (33551/100000)⟩, ⟨145, true, (311363/1000000)⟩, ⟨389, true, (208699/500000)⟩, ⟨139, true, (347657/1000000)⟩, ⟨137, true, (320127/1000000)⟩, ⟨259, true, (98131/250000)⟩, ⟨245, true, (190903/500000)⟩, ⟨239, true, (390911/1000000)⟩, ⟨237, true, (165897/500000)⟩, ⟨15, true, (178439/500000)⟩, ⟨24, true, (61437/200000)⟩, ⟨135, true, (713057/1000000)⟩, ⟨249, true, (710377/1000000)⟩, ⟨89, true, (185919/250000)⟩, ⟨457, true, (125363/1000000)⟩, ⟨78, true, (81221/200000)⟩, ⟨37, true, (49141/125000)⟩, ⟨78, false, (36337/62500)⟩, ⟨17, true, (85439/500000)⟩, ⟨26, true, (24237/200000)⟩, ⟨456, true, (97903/500000)⟩, ⟨467, true, (151679/1000000)⟩, ⟨247, true, (23649/62500)⟩, ⟨478, true, (15303/100000)⟩, ⟨345, false, (11689/40000)⟩, ⟨13, true, (343639/1000000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨58, false, (217801/250000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 36, 37, 39, 43, 44, 46, 47, 48, 50, 51, 55, 56, 57, 58, 64, 65, 66, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [34, 88, 32, 0, 48, 43, 65], ⟨146, true, (217389/1000000)⟩⟩, ⟨.polynomial 116, [85, 10, 26, 46, 31, 47, 59], ⟨347, true, (264081/1000000)⟩⟩, ⟨.polynomial 95, [77, 29, 23, 75, 82, 74, 49], ⟨178, true, (182469/1000000)⟩⟩, ⟨.polynomial 96, [32, 26, 77, 17, 31, 15, 62], ⟨568, true, (227091/1000000)⟩⟩, ⟨.polynomial 98, [26, 92, 4], ⟨34, true, (378647/1000000)⟩⟩, ⟨.polynomial 100, [8, 90, 1], ⟨58, true, (275859/500000)⟩⟩, ⟨.polynomial 36, [21, 91, 75], ⟨18, true, (185867/500000)⟩⟩, ⟨.polynomial 117, [92, 8, 67], ⟨689, false, (98221/200000)⟩⟩]
def state31 : List Endpoint := [⟨689, false, (98221/200000)⟩, ⟨18, true, (185867/500000)⟩, ⟨58, true, (275859/500000)⟩, ⟨34, true, (378647/1000000)⟩, ⟨568, true, (227091/1000000)⟩, ⟨178, true, (182469/1000000)⟩, ⟨347, true, (264081/1000000)⟩, ⟨146, true, (217389/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 102, [6, 84, 17], ⟨349, true, (116641/250000)⟩⟩, ⟨.polynomial 45, [27, 85, 79], ⟨359, true, (396129/1000000)⟩⟩, ⟨.polynomial 50, [54, 19, 78], ⟨469, true, (177081/500000)⟩⟩, ⟨.polynomial 51, [8, 19, 78], ⟨189, true, (193263/500000)⟩⟩, ⟨.polynomial 52, [19, 80, 79], ⟨689, true, (6821/20000)⟩⟩, ⟨.polynomial 56, [45], ⟨13, true, (178439/500000)⟩⟩, ⟨.polynomial 57, [38], ⟨134, false, (688637/1000000)⟩⟩, ⟨.polynomial 58, [32], ⟨135, false, (856753/1000000)⟩⟩]
def state32 : List Endpoint := [⟨135, false, (856753/1000000)⟩, ⟨134, false, (688637/1000000)⟩, ⟨13, true, (178439/500000)⟩, ⟨689, true, (6821/20000)⟩, ⟨189, true, (193263/500000)⟩, ⟨469, true, (177081/500000)⟩, ⟨359, true, (396129/1000000)⟩, ⟨349, true, (116641/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [50], ⟨345, false, (286943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [83, 17, 105, 39, 49, 51, 41], ⟨156, true, (186689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 18, 106, 40, 105, 36, 55], ⟨567, true, (573/5000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [85, 19, 107, 41, 60, 46, 92], ⟨167, true, (17363/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [83, 92, 61, 107, 62, 102, 24], ⟨267, true, (56613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 17, 106, 24, 107, 92, 9], ⟨169, true, (171039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [83, 92, 33, 109, 55, 51, 57], ⟨247, true, (389431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [84, 93, 34, 110, 111, 66, 12], ⟨467, true, (81347/500000)⟩⟩]
def state33 : List Endpoint := [⟨467, true, (81347/500000)⟩, ⟨247, true, (389431/1000000)⟩, ⟨169, true, (171039/1000000)⟩, ⟨267, true, (56613/500000)⟩, ⟨167, true, (17363/125000)⟩, ⟨567, true, (573/5000)⟩, ⟨156, true, (186689/500000)⟩, ⟨345, false, (286943/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [64, 31, 109, 26, 117, 55, 108], ⟨236, true, (131197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [85, 12, 26, 110, 85], ⟨69, false, (218577/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [86, 13, 27, 111, 20, 42], ⟨568, true, (234853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [87, 94, 38, 65, 13, 84, 83], ⟨137, false, (19817/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [87, 17, 33, 111, 112, 108, 53], ⟨368, true, (7997/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 38, 39, 6, 113, 109, 54], ⟨378, true, (239361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 17, 35, 44, 59, 105, 104], ⟨456, true, (103557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 30, 110, 31, 124, 64, 123], ⟨26, true, (4877/40000)⟩⟩]
def state34 : List Endpoint := [⟨26, true, (4877/40000)⟩, ⟨456, true, (103557/500000)⟩, ⟨378, true, (239361/1000000)⟩, ⟨368, true, (7997/62500)⟩, ⟨137, false, (19817/40000)⟩, ⟨568, true, (234853/1000000)⟩, ⟨69, false, (218577/500000)⟩, ⟨236, true, (131197/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨26, true, (4877/40000)⟩, ⟨456, true, (103557/500000)⟩, ⟨378, true, (239361/1000000)⟩, ⟨368, true, (7997/62500)⟩, ⟨137, false, (19817/40000)⟩, ⟨568, true, (234853/1000000)⟩, ⟨69, false, (218577/500000)⟩, ⟨236, true, (131197/1000000)⟩, ⟨467, true, (81347/500000)⟩, ⟨247, true, (389431/1000000)⟩, ⟨169, true, (171039/1000000)⟩, ⟨267, true, (56613/500000)⟩, ⟨167, true, (17363/125000)⟩, ⟨567, true, (573/5000)⟩, ⟨156, true, (186689/500000)⟩, ⟨345, false, (286943/1000000)⟩, ⟨135, false, (856753/1000000)⟩, ⟨134, false, (688637/1000000)⟩, ⟨13, true, (178439/500000)⟩, ⟨689, true, (6821/20000)⟩, ⟨189, true, (193263/500000)⟩, ⟨359, true, (396129/1000000)⟩, ⟨349, true, (116641/250000)⟩, ⟨689, false, (98221/200000)⟩, ⟨18, true, (185867/500000)⟩, ⟨34, true, (378647/1000000)⟩, ⟨178, true, (182469/1000000)⟩, ⟨347, true, (264081/1000000)⟩, ⟨69, true, (287099/1000000)⟩, ⟨56, true, (231627/1000000)⟩, ⟨269, true, (186827/1000000)⟩, ⟨47, true, (223823/1000000)⟩, ⟨678, true, (3101/20000)⟩, ⟨479, true, (109483/1000000)⟩, ⟨38, true, (135159/1000000)⟩, ⟨345, true, (143247/1000000)⟩, ⟨357, true, (210129/1000000)⟩, ⟨248, true, (21389/125000)⟩, ⟨356, true, (10787/62500)⟩, ⟨145, true, (311363/1000000)⟩, ⟨139, true, (347657/1000000)⟩, ⟨15, true, (178439/500000)⟩, ⟨89, true, (185919/250000)⟩, ⟨457, true, (125363/1000000)⟩, ⟨37, true, (49141/125000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨158, false, (811212820591/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨145, false, (4131481139/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 33, 35, 37, 38, 39, 41, 45, 49, 50, 51, 52, 56, 58, 64, 68, 69, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [16, 14, 73, 38, 18, 41], ⟨16, true, (48567/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [5, 13, 73, 74, 19, 45], ⟨36, true, (140789/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [53, 64, 72, 4, 20, 26, 82], ⟨17, true, (4423/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [54, 65, 73, 5, 37, 59], ⟨78, false, (580819/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [55, 66, 74, 6, 44, 24], ⟨179, true, (113549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 71, 72, 48, 30, 89, 23], ⟨37, true, (3241/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 1, 39, 73, 88, 5, 34], ⟨67, true, (38397/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [54, 69, 2, 33, 46, 76, 75], ⟨457, true, (25201/200000)⟩⟩]
def state35 : List Endpoint := [⟨457, true, (25201/200000)⟩, ⟨67, true, (38397/250000)⟩, ⟨37, true, (3241/8000)⟩, ⟨179, true, (113549/1000000)⟩, ⟨78, false, (580819/1000000)⟩, ⟨17, true, (4423/25000)⟩, ⟨36, true, (140789/1000000)⟩, ⟨16, true, (48567/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [31, 70, 71, 40, 36, 50], ⟨79, true, (48799/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [32, 71, 72, 41, 73, 56], ⟨178, false, (364637/1000000)⟩⟩, ⟨.polynomial 59, [3, 73], ⟨89, true, (376719/500000)⟩⟩, ⟨.polynomial 60, [22, 74], ⟨249, true, (178269/250000)⟩⟩, ⟨.polynomial 61, [23, 75], ⟨289, true, (178269/250000)⟩⟩, ⟨.polynomial 62, [85, 26], ⟨135, true, (14289/20000)⟩⟩, ⟨.polynomial 63, [14, 96, 91], ⟨24, true, (12317/40000)⟩⟩, ⟨.polynomial 64, [13, 43, 86], ⟨39, true, (65111/125000)⟩⟩]
def state36 : List Endpoint := [⟨39, true, (65111/125000)⟩, ⟨24, true, (12317/40000)⟩, ⟨135, true, (14289/20000)⟩, ⟨289, true, (178269/250000)⟩, ⟨249, true, (178269/250000)⟩, ⟨89, true, (376719/500000)⟩, ⟨178, false, (364637/1000000)⟩, ⟨79, true, (48799/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 104, [47, 7, 49], ⟨49, true, (264251/500000)⟩⟩, ⟨.polynomial 66, [98, 14, 83], ⟨15, true, (9073/25000)⟩⟩, ⟨.polynomial 105, [47, 97, 23], ⟨58, true, (13987/25000)⟩⟩, ⟨.polynomial 118, [100, 10, 84], ⟨59, true, (95299/250000)⟩⟩, ⟨.polynomial 67, [27, 31, 92], ⟨237, true, (337423/1000000)⟩⟩, ⟨.polynomial 68, [28, 51, 92], ⟨239, true, (25689/62500)⟩⟩, ⟨.polynomial 1, [99, 98, 23], ⟨245, true, (196557/500000)⟩⟩, ⟨.polynomial 70, [96, 95, 35], ⟨137, true, (40613/125000)⟩⟩]
def state37 : List Endpoint := [⟨137, true, (40613/125000)⟩, ⟨245, true, (196557/500000)⟩, ⟨239, true, (25689/62500)⟩, ⟨237, true, (337423/1000000)⟩, ⟨59, true, (95299/250000)⟩, ⟨58, true, (13987/25000)⟩, ⟨15, true, (9073/25000)⟩, ⟨49, true, (264251/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [97, 27, 88], ⟨138, true, (9811/31250)⟩⟩, ⟨.polynomial 72, [98, 96, 35], ⟨139, true, (357039/1000000)⟩⟩, ⟨.polynomial 3, [28, 96, 88], ⟨389, true, (425361/1000000)⟩⟩, ⟨.polynomial 73, [19, 94, 93], ⟨145, true, (62401/200000)⟩⟩, ⟨.polynomial 74, [36, 61, 91], ⟨469, true, (365177/1000000)⟩⟩, ⟨.polynomial 119, [42, 94, 92], ⟨569, true, (1503/5000)⟩⟩, ⟨.polynomial 106, [56, 25, 92], ⟨189, true, (194509/500000)⟩⟩, ⟨.polynomial 107, [10, 68, 109, 40, 76], ⟨234, true, (20187/125000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (20187/125000)⟩, ⟨189, true, (194509/500000)⟩, ⟨569, true, (1503/5000)⟩, ⟨469, true, (365177/1000000)⟩, ⟨145, true, (62401/200000)⟩, ⟨389, true, (425361/1000000)⟩, ⟨139, true, (357039/1000000)⟩, ⟨138, true, (9811/31250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 120, [119, 8, 50, 11, 78], ⟨123, true, (122429/500000)⟩⟩, ⟨.polynomial 109, [51, 105, 27, 106, 37], ⟨36, true, (143041/1000000)⟩⟩, ⟨.polynomial 79, [69, 9, 108, 20, 51], ⟨358, true, (2528/15625)⟩⟩, ⟨.polynomial 110, [21, 107, 71, 108, 39], ⟨356, true, (173559/1000000)⟩⟩, ⟨.polynomial 111, [4, 105, 13, 110, 51], ⟨248, true, (22469/125000)⟩⟩, ⟨.polynomial 80, [111, 105, 59, 106, 52], ⟨489, true, (90679/500000)⟩⟩, ⟨.polynomial 13, [122, 104, 119, 24, 96], ⟨357, true, (210351/1000000)⟩⟩, ⟨.polynomial 112, [25, 108, 4, 11, 87], ⟨345, true, (72067/500000)⟩⟩]
def state39 : List Endpoint := [⟨345, true, (72067/500000)⟩, ⟨357, true, (210351/1000000)⟩, ⟨489, true, (90679/500000)⟩, ⟨248, true, (22469/125000)⟩, ⟨356, true, (173559/1000000)⟩, ⟨358, true, (2528/15625)⟩, ⟨36, true, (143041/1000000)⟩, ⟨123, true, (122429/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨345, true, (72067/500000)⟩, ⟨357, true, (210351/1000000)⟩, ⟨489, true, (90679/500000)⟩, ⟨248, true, (22469/125000)⟩, ⟨356, true, (173559/1000000)⟩, ⟨358, true, (2528/15625)⟩, ⟨36, true, (143041/1000000)⟩, ⟨123, true, (122429/500000)⟩, ⟨234, true, (20187/125000)⟩, ⟨189, true, (194509/500000)⟩, ⟨569, true, (1503/5000)⟩, ⟨469, true, (365177/1000000)⟩, ⟨145, true, (62401/200000)⟩, ⟨389, true, (425361/1000000)⟩, ⟨139, true, (357039/1000000)⟩, ⟨137, true, (40613/125000)⟩, ⟨245, true, (196557/500000)⟩, ⟨239, true, (25689/62500)⟩, ⟨237, true, (337423/1000000)⟩, ⟨59, true, (95299/250000)⟩, ⟨58, true, (13987/25000)⟩, ⟨15, true, (9073/25000)⟩, ⟨49, true, (264251/500000)⟩, ⟨39, true, (65111/125000)⟩, ⟨24, true, (12317/40000)⟩, ⟨135, true, (14289/20000)⟩, ⟨289, true, (178269/250000)⟩, ⟨249, true, (178269/250000)⟩, ⟨89, true, (376719/500000)⟩, ⟨178, false, (364637/1000000)⟩, ⟨457, true, (25201/200000)⟩, ⟨37, true, (3241/8000)⟩, ⟨78, false, (580819/1000000)⟩, ⟨17, true, (4423/25000)⟩, ⟨26, true, (4877/40000)⟩, ⟨456, true, (103557/500000)⟩, ⟨69, false, (218577/500000)⟩, ⟨236, true, (131197/1000000)⟩, ⟨467, true, (81347/500000)⟩, ⟨247, true, (389431/1000000)⟩, ⟨267, true, (56613/500000)⟩, ⟨156, true, (186689/500000)⟩, ⟨345, false, (286943/1000000)⟩, ⟨135, false, (856753/1000000)⟩, ⟨134, false, (688637/1000000)⟩, ⟨13, true, (178439/500000)⟩, ⟨689, true, (6821/20000)⟩, ⟨359, true, (396129/1000000)⟩, ⟨347, true, (264081/1000000)⟩, ⟨56, true, (231627/1000000)⟩, ⟨269, true, (186827/1000000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3868518861/8000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (28914381953/100000000000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 40, 41, 46, 47, 48, 49, 51, 54, 55, 56, 57, 58, 59, 61, 67, 69, 70, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [5, 72, 47, 73, 42], ⟨589, true, (7233/40000)⟩⟩, ⟨.polynomial 82, [46, 42, 22, 78, 44], ⟨16, true, (48731/250000)⟩⟩, ⟨.polynomial 113, [36, 48, 85, 52, 38], ⟨268, true, (67433/500000)⟩⟩, ⟨.polynomial 121, [89, 49, 86, 14, 39], ⟨468, true, (75121/500000)⟩⟩, ⟨.polynomial 122, [53, 50, 87, 14, 40], ⟨568, true, (48931/200000)⟩⟩, ⟨.polynomial 16, [28, 71, 33, 79, 60], ⟨79, true, (6159/31250)⟩⟩, ⟨.polynomial 17, [23, 72, 32, 80, 61], ⟨279, true, (86927/500000)⟩⟩, ⟨.polynomial 18, [34, 73, 0, 9, 65], ⟨479, true, (113359/1000000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (113359/1000000)⟩, ⟨279, true, (86927/500000)⟩, ⟨79, true, (6159/31250)⟩, ⟨568, true, (48931/200000)⟩, ⟨468, true, (75121/500000)⟩, ⟨268, true, (67433/500000)⟩, ⟨16, true, (48731/250000)⟩, ⟨589, true, (7233/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 114, [22, 74, 82, 17, 63], ⟨179, true, (23077/200000)⟩⟩, ⟨.polynomial 123, [86, 28, 84, 30, 23, 58, 73], ⟨169, true, (177213/1000000)⟩⟩, ⟨.polynomial 21, [76, 59, 56, 95, 77, 30, 71], ⟨678, true, (83891/500000)⟩⟩, ⟨.polynomial 88, [11, 44, 23, 42, 90, 96, 54], ⟨47, true, (229789/1000000)⟩⟩, ⟨.polynomial 89, [52, 40, 79, 101, 5, 95, 44], ⟨269, true, (38587/200000)⟩⟩, ⟨.polynomial 90, [38, 47, 34, 50, 58, 93, 77], ⟨126, true, (48973/250000)⟩⟩, ⟨.polynomial 124, [38, 91, 95, 59, 100, 21, 58], ⟨26, true, (122849/1000000)⟩⟩, ⟨.polynomial 91, [102, 92, 50, 60, 101, 40, 59], ⟨56, true, (242869/1000000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (242869/1000000)⟩, ⟨26, true, (122849/1000000)⟩, ⟨126, true, (48973/250000)⟩, ⟨269, true, (38587/200000)⟩, ⟨47, true, (229789/1000000)⟩, ⟨678, true, (83891/500000)⟩, ⟨169, true, (177213/1000000)⟩, ⟨179, true, (23077/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 115, [102, 31, 54, 61, 4, 93, 60], ⟨67, true, (6369/40000)⟩⟩, ⟨.polynomial 92, [103, 31, 28, 62, 39, 94, 61], ⟨69, true, (7721/25000)⟩⟩, ⟨.polynomial 92, [104, 32, 29, 63, 40, 95, 54], ⟨134, true, (121627/250000)⟩⟩, ⟨.polynomial 125, [101, 30, 32, 100, 36, 15, 77], ⟨346, true, (156721/1000000)⟩⟩, ⟨.polynomial 126, [108, 91, 41, 68, 65, 50, 63], ⟨47, true, (22981/100000)⟩⟩, ⟨.polynomial 95, [94, 36, 26, 92, 99, 91, 50], ⟨345, true, (2957/20000)⟩⟩, ⟨.polynomial 95, [95, 37, 27, 93, 100, 92, 64], ⟨178, true, (187883/1000000)⟩⟩, ⟨.polynomial 97, [31, 89, 62, 36, 41, 25, 81], ⟨347, true, (280211/1000000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (280211/1000000)⟩, ⟨178, true, (187883/1000000)⟩, ⟨345, true, (2957/20000)⟩, ⟨47, true, (22981/100000)⟩, ⟨346, true, (156721/1000000)⟩, ⟨134, true, (121627/250000)⟩, ⟨69, true, (7721/25000)⟩, ⟨67, true, (6369/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨347, true, (280211/1000000)⟩, ⟨178, true, (187883/1000000)⟩, ⟨345, true, (2957/20000)⟩, ⟨47, true, (22981/100000)⟩, ⟨346, true, (156721/1000000)⟩, ⟨134, true, (121627/250000)⟩, ⟨69, true, (7721/25000)⟩, ⟨67, true, (6369/40000)⟩, ⟨56, true, (242869/1000000)⟩, ⟨26, true, (122849/1000000)⟩, ⟨126, true, (48973/250000)⟩, ⟨269, true, (38587/200000)⟩, ⟨678, true, (83891/500000)⟩, ⟨169, true, (177213/1000000)⟩, ⟨179, true, (23077/200000)⟩, ⟨479, true, (113359/1000000)⟩, ⟨279, true, (86927/500000)⟩, ⟨79, true, (6159/31250)⟩, ⟨568, true, (48931/200000)⟩, ⟨468, true, (75121/500000)⟩, ⟨268, true, (67433/500000)⟩, ⟨16, true, (48731/250000)⟩, ⟨589, true, (7233/40000)⟩, ⟨357, true, (210351/1000000)⟩, ⟨489, true, (90679/500000)⟩, ⟨248, true, (22469/125000)⟩, ⟨356, true, (173559/1000000)⟩, ⟨36, true, (143041/1000000)⟩, ⟨569, true, (1503/5000)⟩, ⟨145, true, (62401/200000)⟩, ⟨389, true, (425361/1000000)⟩, ⟨137, true, (40613/125000)⟩, ⟨245, true, (196557/500000)⟩, ⟨237, true, (337423/1000000)⟩, ⟨15, true, (9073/25000)⟩, ⟨135, true, (14289/20000)⟩, ⟨289, true, (178269/250000)⟩, ⟨249, true, (178269/250000)⟩, ⟨89, true, (376719/500000)⟩, ⟨457, true, (25201/200000)⟩, ⟨78, false, (580819/1000000)⟩, ⟨17, true, (4423/25000)⟩, ⟨456, true, (103557/500000)⟩, ⟨467, true, (81347/500000)⟩, ⟨278, false, (581771/1000000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 34, 36, 37, 39, 40, 42, 45, 49, 50, 51, 52, 54, 56, 57, 59, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 127, [9, 78, 73], ⟨24, true, (308849/1000000)⟩⟩, ⟨.polynomial 98, [28, 79, 5], ⟨34, true, (196381/500000)⟩⟩, ⟨.polynomial 33, [80, 77, 21], ⟨48, true, (168121/500000)⟩⟩, ⟨.polynomial 100, [11, 78, 21], ⟨58, true, (145131/250000)⟩⟩, ⟨.polynomial 36, [25, 79, 65], ⟨18, true, (95231/250000)⟩⟩, ⟨.polynomial 101, [12, 80, 17], ⟨78, true, (420007/1000000)⟩⟩, ⟨.polynomial 117, [81, 12, 59], ⟨689, false, (117341/250000)⟩⟩, ⟨.polynomial 102, [7, 74, 22], ⟨349, true, (48657/100000)⟩⟩]
def state43 : List Endpoint := [⟨349, true, (48657/100000)⟩, ⟨689, false, (117341/250000)⟩, ⟨78, true, (420007/1000000)⟩, ⟨18, true, (95231/250000)⟩, ⟨58, true, (145131/250000)⟩, ⟨48, true, (168121/500000)⟩, ⟨34, true, (196381/500000)⟩, ⟨24, true, (308849/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [78, 76, 21], ⟨139, true, (363213/1000000)⟩⟩, ⟨.polynomial 50, [52, 24, 69], ⟨469, true, (369053/1000000)⟩⟩, ⟨.polynomial 51, [11, 24, 69], ⟨189, true, (99067/250000)⟩⟩, ⟨.polynomial 52, [23, 71, 70], ⟨689, true, (176891/500000)⟩⟩, ⟨.polynomial 56, [46], ⟨13, true, (9073/25000)⟩⟩, ⟨.polynomial 57, [42], ⟨134, false, (137599/200000)⟩⟩, ⟨.polynomial 57, [19], ⟨145, false, (128373/250000)⟩⟩, ⟨.polynomial 58, [17], ⟨135, false, (17043/20000)⟩⟩]
def state44 : List Endpoint := [⟨135, false, (17043/20000)⟩, ⟨145, false, (128373/250000)⟩, ⟨134, false, (137599/200000)⟩, ⟨13, true, (9073/25000)⟩, ⟨689, true, (176891/500000)⟩, ⟨189, true, (99067/250000)⟩, ⟨469, true, (369053/1000000)⟩, ⟨139, true, (363213/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [51], ⟨345, false, (5711/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 21, 95, 44, 51, 52, 46], ⟨156, true, (375881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 22, 96, 45, 95, 41, 57], ⟨567, true, (57497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 23, 97, 46, 60, 50, 83], ⟨167, true, (141841/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 83, 61, 97, 29, 92, 30], ⟨267, true, (114193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 83, 38, 98, 20, 53, 58], ⟨247, true, (395219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 84, 39, 99, 100, 64, 12], ⟨467, true, (169749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [63, 35, 98, 30, 105, 56, 97], ⟨236, true, (16517/125000)⟩⟩]
def state45 : List Endpoint := [⟨236, true, (16517/125000)⟩, ⟨467, true, (169749/1000000)⟩, ⟨247, true, (395219/1000000)⟩, ⟨267, true, (114193/1000000)⟩, ⟨167, true, (141841/1000000)⟩, ⟨567, true, (57497/500000)⟩, ⟨156, true, (375881/1000000)⟩, ⟨345, false, (5711/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [64, 36, 99, 31, 100, 38, 13], ⟨169, true, (179721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [78, 13, 31, 100, 78], ⟨68, false, (104291/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [79, 14, 32, 101, 79], ⟨69, false, (212211/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [80, 15, 33, 102, 24, 51], ⟨468, true, (77951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [81, 16, 34, 103, 24, 50], ⟨568, true, (63761/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [82, 88, 46, 23, 16, 79, 78], ⟨137, false, (123659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 20, 41, 103, 104, 101, 60], ⟨368, true, (12881/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 46, 47, 9, 105, 102, 61], ⟨378, true, (122591/500000)⟩⟩]
def state46 : List Endpoint := [⟨378, true, (122591/500000)⟩, ⟨368, true, (12881/100000)⟩, ⟨137, false, (123659/250000)⟩, ⟨568, true, (63761/250000)⟩, ⟨468, true, (77951/500000)⟩, ⟨69, false, (212211/500000)⟩, ⟨68, false, (104291/500000)⟩, ⟨169, true, (179721/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [76, 44, 52, 11, 76], ⟨268, false, (74949/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [84, 21, 44, 53, 65, 99, 98], ⟨456, true, (216009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [18, 16, 104, 60, 21, 68], ⟨16, true, (19969/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [83, 94, 102, 3, 22, 30, 111], ⟨17, true, (44819/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [84, 95, 103, 4, 27, 25], ⟨179, true, (117461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 100, 101, 76, 35, 116, 24], ⟨37, true, (102953/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [85, 1, 53, 102, 116, 3, 44], ⟨67, true, (79943/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [86, 2, 54, 103, 36, 34, 77], ⟨78, true, (8549/20000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (8549/20000)⟩, ⟨67, true, (79943/500000)⟩, ⟨37, true, (102953/250000)⟩, ⟨179, true, (117461/1000000)⟩, ⟨17, true, (44819/250000)⟩, ⟨16, true, (19969/100000)⟩, ⟨456, true, (216009/1000000)⟩, ⟨268, false, (74949/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨78, true, (8549/20000)⟩, ⟨67, true, (79943/500000)⟩, ⟨37, true, (102953/250000)⟩, ⟨179, true, (117461/1000000)⟩, ⟨17, true, (44819/250000)⟩, ⟨456, true, (216009/1000000)⟩, ⟨268, false, (74949/250000)⟩, ⟨378, true, (122591/500000)⟩, ⟨368, true, (12881/100000)⟩, ⟨137, false, (123659/250000)⟩, ⟨568, true, (63761/250000)⟩, ⟨468, true, (77951/500000)⟩, ⟨69, false, (212211/500000)⟩, ⟨68, false, (104291/500000)⟩, ⟨169, true, (179721/1000000)⟩, ⟨236, true, (16517/125000)⟩, ⟨467, true, (169749/1000000)⟩, ⟨247, true, (395219/1000000)⟩, ⟨267, true, (114193/1000000)⟩, ⟨167, true, (141841/1000000)⟩, ⟨567, true, (57497/500000)⟩, ⟨156, true, (375881/1000000)⟩, ⟨345, false, (5711/20000)⟩, ⟨135, false, (17043/20000)⟩, ⟨134, false, (137599/200000)⟩, ⟨13, true, (9073/25000)⟩, ⟨689, true, (176891/500000)⟩, ⟨349, true, (48657/100000)⟩, ⟨689, false, (117341/250000)⟩, ⟨48, true, (168121/500000)⟩, ⟨24, true, (308849/1000000)⟩, ⟨347, true, (280211/1000000)⟩, ⟨178, true, (187883/1000000)⟩, ⟨345, true, (2957/20000)⟩, ⟨47, true, (22981/100000)⟩, ⟨134, true, (121627/250000)⟩, ⟨69, true, (7721/25000)⟩, ⟨56, true, (242869/1000000)⟩, ⟨26, true, (122849/1000000)⟩, ⟨269, true, (38587/200000)⟩, ⟨678, true, (83891/500000)⟩, ⟨479, true, (113359/1000000)⟩, ⟨589, true, (7233/40000)⟩, ⟨357, true, (210351/1000000)⟩, ⟨248, true, (22469/125000)⟩, ⟨569, true, (1503/5000)⟩, ⟨145, true, (62401/200000)⟩, ⟨289, true, (178269/250000)⟩, ⟨89, true, (376719/500000)⟩, ⟨37, false, (76899/125000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨15, false, (582481124169/1000000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 37, 39, 40, 41, 42, 43, 45, 46, 48, 49, 51, 52, 55, 62, 63, 65, 68, 69, 76, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [50, 63, 3, 32, 46, 69, 68], ⟨457, true, (63051/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [29, 64, 65, 41, 82, 30, 61], ⟨47, false, (412499/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [30, 65, 66, 42, 80, 14], ⟨67, false, (47561/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [31, 66, 67, 43, 16, 60], ⟨78, false, (141823/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [32, 67, 68, 44, 40, 52], ⟨79, true, (2631/12500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [33, 68, 69, 45, 11, 60], ⟨278, false, (290249/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [34, 69, 70, 46, 45, 53], ⟨279, true, (179517/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [35, 70, 71, 47, 52, 49], ⟨579, true, (95389/1000000)⟩⟩]
def state48 : List Endpoint := [⟨579, true, (95389/1000000)⟩, ⟨279, true, (179517/1000000)⟩, ⟨278, false, (290249/500000)⟩, ⟨79, true, (2631/12500)⟩, ⟨78, false, (141823/250000)⟩, ⟨67, false, (47561/200000)⟩, ⟨47, false, (412499/1000000)⟩, ⟨457, true, (63051/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [36, 71, 72, 48, 73, 58], ⟨178, false, (88257/250000)⟩⟩, ⟨.polynomial 59, [10, 73], ⟨89, true, (94967/125000)⟩⟩, ⟨.polynomial 60, [28, 74], ⟨249, true, (714043/1000000)⟩⟩, ⟨.polynomial 61, [29, 75], ⟨289, true, (714043/1000000)⟩⟩, ⟨.polynomial 62, [84, 32], ⟨135, true, (178711/250000)⟩⟩, ⟨.polynomial 65, [94, 91, 24], ⟨48, true, (170951/500000)⟩⟩, ⟨.polynomial 104, [48, 9, 55], ⟨49, true, (553649/1000000)⟩⟩, ⟨.polynomial 66, [95, 19, 81], ⟨15, true, (91319/250000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (91319/250000)⟩, ⟨49, true, (553649/1000000)⟩, ⟨48, true, (170951/500000)⟩, ⟨135, true, (178711/250000)⟩, ⟨289, true, (714043/1000000)⟩, ⟨249, true, (714043/1000000)⟩, ⟨89, true, (94967/125000)⟩, ⟨178, false, (88257/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 105, [53, 94, 26], ⟨58, true, (590913/1000000)⟩⟩, ⟨.polynomial 118, [97, 12, 9], ⟨59, true, (398869/1000000)⟩⟩, ⟨.polynomial 67, [33, 36, 90], ⟨237, true, (339329/1000000)⟩⟩, ⟨.polynomial 68, [34, 58, 90], ⟨239, true, (418071/1000000)⟩⟩, ⟨.polynomial 1, [96, 95, 25], ⟨245, true, (402009/1000000)⟩⟩, ⟨.polynomial 128, [64, 91, 13], ⟨359, true, (19937/50000)⟩⟩, ⟨.polynomial 70, [95, 94, 41], ⟨137, true, (327841/1000000)⟩⟩, ⟨.polynomial 71, [96, 31, 88], ⟨138, true, (31481/100000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (31481/100000)⟩, ⟨137, true, (327841/1000000)⟩, ⟨359, true, (19937/50000)⟩, ⟨245, true, (402009/1000000)⟩, ⟨239, true, (418071/1000000)⟩, ⟨237, true, (339329/1000000)⟩, ⟨59, true, (398869/1000000)⟩, ⟨58, true, (590913/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [97, 95, 38], ⟨139, true, (365721/1000000)⟩⟩, ⟨.polynomial 3, [32, 95, 88], ⟨389, true, (215591/500000)⟩⟩, ⟨.polynomial 73, [25, 93, 92], ⟨145, true, (156051/500000)⟩⟩, ⟨.polynomial 74, [43, 68, 91], ⟨469, true, (94027/250000)⟩⟩, ⟨.polynomial 119, [48, 20, 92], ⟨569, true, (303383/1000000)⟩⟩, ⟨.polynomial 106, [61, 32, 92], ⟨189, true, (49793/125000)⟩⟩, ⟨.polynomial 107, [11, 74, 107, 47, 24], ⟨234, true, (16839/100000)⟩⟩, ⟨.polynomial 120, [116, 8, 56, 12, 80], ⟨123, true, (12487/50000)⟩⟩]
def state51 : List Endpoint := [⟨123, true, (12487/50000)⟩, ⟨234, true, (16839/100000)⟩, ⟨189, true, (49793/125000)⟩, ⟨569, true, (303383/1000000)⟩, ⟨469, true, (94027/250000)⟩, ⟨145, true, (156051/500000)⟩, ⟨389, true, (215591/500000)⟩, ⟨139, true, (365721/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 109, [57, 104, 34, 105, 41], ⟨36, true, (72831/500000)⟩⟩, ⟨.polynomial 79, [66, 9, 107, 20, 57], ⟨358, true, (164281/1000000)⟩⟩, ⟨.polynomial 129, [64, 102, 19, 13, 90], ⟨45, true, (291139/1000000)⟩⟩, ⟨.polynomial 111, [4, 104, 14, 109, 57], ⟨248, true, (185771/1000000)⟩⟩, ⟨.polynomial 80, [110, 104, 63, 105, 58], ⟨489, true, (94379/500000)⟩⟩, ⟨.polynomial 13, [119, 103, 117, 24, 96], ⟨357, true, (105207/500000)⟩⟩, ⟨.polynomial 81, [4, 106, 16, 107, 60], ⟨589, true, (22921/125000)⟩⟩, ⟨.polynomial 82, [64, 60, 23, 112, 62], ⟨16, true, (199947/1000000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (199947/1000000)⟩, ⟨589, true, (22921/125000)⟩, ⟨357, true, (105207/500000)⟩, ⟨489, true, (94379/500000)⟩, ⟨248, true, (185771/1000000)⟩, ⟨45, true, (291139/1000000)⟩, ⟨358, true, (164281/1000000)⟩, ⟨36, true, (72831/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨16, true, (199947/1000000)⟩, ⟨589, true, (22921/125000)⟩, ⟨357, true, (105207/500000)⟩, ⟨489, true, (94379/500000)⟩, ⟨248, true, (185771/1000000)⟩, ⟨45, true, (291139/1000000)⟩, ⟨358, true, (164281/1000000)⟩, ⟨36, true, (72831/500000)⟩, ⟨123, true, (12487/50000)⟩, ⟨234, true, (16839/100000)⟩, ⟨189, true, (49793/125000)⟩, ⟨569, true, (303383/1000000)⟩, ⟨469, true, (94027/250000)⟩, ⟨145, true, (156051/500000)⟩, ⟨389, true, (215591/500000)⟩, ⟨139, true, (365721/1000000)⟩, ⟨137, true, (327841/1000000)⟩, ⟨245, true, (402009/1000000)⟩, ⟨239, true, (418071/1000000)⟩, ⟨237, true, (339329/1000000)⟩, ⟨59, true, (398869/1000000)⟩, ⟨58, true, (590913/1000000)⟩, ⟨15, true, (91319/250000)⟩, ⟨49, true, (553649/1000000)⟩, ⟨48, true, (170951/500000)⟩, ⟨135, true, (178711/250000)⟩, ⟨289, true, (714043/1000000)⟩, ⟨249, true, (714043/1000000)⟩, ⟨89, true, (94967/125000)⟩, ⟨178, false, (88257/250000)⟩, ⟨279, true, (179517/1000000)⟩, ⟨278, false, (290249/500000)⟩, ⟨78, false, (141823/250000)⟩, ⟨67, false, (47561/200000)⟩, ⟨47, false, (412499/1000000)⟩, ⟨457, true, (63051/500000)⟩, ⟨78, true, (8549/20000)⟩, ⟨37, true, (102953/250000)⟩, ⟨456, true, (216009/1000000)⟩, ⟨69, false, (212211/500000)⟩, ⟨236, true, (16517/125000)⟩, ⟨467, true, (169749/1000000)⟩, ⟨247, true, (395219/1000000)⟩, ⟨267, true, (114193/1000000)⟩, ⟨567, true, (57497/500000)⟩, ⟨345, false, (5711/20000)⟩, ⟨135, false, (17043/20000)⟩, ⟨134, false, (137599/200000)⟩, ⟨13, true, (9073/25000)⟩, ⟨689, true, (176891/500000)⟩, ⟨689, false, (117341/250000)⟩, ⟨24, true, (308849/1000000)⟩, ⟨347, true, (280211/1000000)⟩, ⟨345, true, (2957/20000)⟩, ⟨134, true, (121627/250000)⟩, ⟨69, true, (7721/25000)⟩, ⟨56, true, (242869/1000000)⟩, ⟨26, true, (122849/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨28, true, (3556282953/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 42, 45, 52, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 70, 71, 73, 75, 76, 77, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [48, 73, 22, 16, 46], ⟨17, true, (180137/1000000)⟩⟩, ⟨.polynomial 130, [58, 72, 56, 44, 34], ⟨269, true, (196347/1000000)⟩⟩, ⟨.polynomial 113, [59, 51, 87, 0, 41], ⟨268, true, (72713/500000)⟩⟩, ⟨.polynomial 121, [91, 52, 88, 15, 42], ⟨468, true, (79967/500000)⟩⟩, ⟨.polynomial 122, [60, 53, 89, 15, 43], ⟨568, true, (67231/250000)⟩⟩, ⟨.polynomial 131, [60, 75, 33, 76, 55], ⟨79, true, (13233/62500)⟩⟩, ⟨.polynomial 18, [33, 76, 36, 9, 69], ⟨479, true, (116193/1000000)⟩⟩, ⟨.polynomial 132, [5, 77, 33, 78, 57], ⟨279, true, (36077/200000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (36077/200000)⟩, ⟨479, true, (116193/1000000)⟩, ⟨79, true, (13233/62500)⟩, ⟨568, true, (67231/250000)⟩, ⟨468, true, (79967/500000)⟩, ⟨268, true, (72713/500000)⟩, ⟨269, true, (196347/1000000)⟩, ⟨17, true, (180137/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 114, [23, 78, 85, 18, 68], ⟨179, true, (11817/100000)⟩⟩, ⟨.polynomial 133, [20, 79, 10, 80, 59], ⟨579, true, (19289/200000)⟩⟩, ⟨.polynomial 134, [90, 97, 89, 32, 26, 66, 78], ⟨167, true, (142611/1000000)⟩⟩, ⟨.polynomial 123, [91, 31, 89, 33, 26, 67, 79], ⟨169, true, (186529/1000000)⟩⟩, ⟨.polynomial 21, [82, 68, 61, 99, 83, 33, 78], ⟨678, true, (87997/500000)⟩⟩, ⟨.polynomial 88, [66, 12, 26, 50, 67, 100, 59], ⟨47, true, (29397/125000)⟩⟩, ⟨.polynomial 135, [90, 8, 17, 101, 89, 50, 48], ⟨589, true, (93331/500000)⟩⟩, ⟨.polynomial 89, [58, 43, 86, 105, 7, 100, 47], ⟨269, true, (100579/500000)⟩⟩]
def state54 : List Endpoint := [⟨269, true, (100579/500000)⟩, ⟨589, true, (93331/500000)⟩, ⟨47, true, (29397/125000)⟩, ⟨678, true, (87997/500000)⟩, ⟨169, true, (186529/1000000)⟩, ⟨167, true, (142611/1000000)⟩, ⟨579, true, (19289/200000)⟩, ⟨179, true, (11817/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 90, [41, 73, 38, 56, 64, 98, 84], ⟨126, true, (99067/500000)⟩⟩, ⟨.polynomial 124, [68, 97, 100, 65, 105, 25, 64], ⟨26, true, (24913/200000)⟩⟩, ⟨.polynomial 91, [23, 98, 56, 66, 106, 43, 65], ⟨56, true, (249929/1000000)⟩⟩, ⟨.polynomial 115, [107, 35, 60, 67, 5, 99, 66], ⟨67, true, (165649/1000000)⟩⟩, ⟨.polynomial 92, [59, 67, 108, 35, 43, 100, 32], ⟨13, false, (274521/500000)⟩⟩, ⟨.polynomial 92, [109, 36, 33, 69, 44, 101, 68], ⟨69, true, (161337/500000)⟩⟩, ⟨.polynomial 92, [110, 37, 34, 70, 45, 102, 61], ⟨134, true, (26153/50000)⟩⟩, ⟨.polynomial 125, [107, 35, 37, 106, 41, 19, 86], ⟨346, true, (164447/1000000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (164447/1000000)⟩, ⟨134, true, (26153/50000)⟩, ⟨69, true, (161337/500000)⟩, ⟨13, false, (274521/500000)⟩, ⟨67, true, (165649/1000000)⟩, ⟨56, true, (249929/1000000)⟩, ⟨26, true, (24913/200000)⟩, ⟨126, true, (99067/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 126, [113, 98, 46, 76, 72, 59, 70], ⟨47, true, (23963/100000)⟩⟩, ⟨.polynomial 136, [49, 15, 28, 112, 53, 60, 92], ⟨578, true, (177559/1000000)⟩⟩, ⟨.polynomial 95, [102, 42, 32, 100, 107, 99, 55], ⟨345, true, (154141/1000000)⟩⟩, ⟨.polynomial 95, [103, 43, 33, 101, 108, 100, 72], ⟨178, true, (95283/500000)⟩⟩, ⟨.polynomial 137, [120, 17, 76, 71, 119, 107, 61], ⟨123, true, (133207/500000)⟩⟩, ⟨.polynomial 97, [38, 99, 71, 43, 48, 32, 92], ⟨347, true, (289781/1000000)⟩⟩, ⟨.polynomial 127, [12, 118, 113], ⟨24, true, (62113/200000)⟩⟩, ⟨.polynomial 98, [38, 119, 7], ⟨34, true, (403109/1000000)⟩⟩]
def state56 : List Endpoint := [⟨34, true, (403109/1000000)⟩, ⟨24, true, (62113/200000)⟩, ⟨347, true, (289781/1000000)⟩, ⟨123, true, (133207/500000)⟩, ⟨178, true, (95283/500000)⟩, ⟨345, true, (154141/1000000)⟩, ⟨578, true, (177559/1000000)⟩, ⟨47, true, (23963/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨34, true, (403109/1000000)⟩, ⟨24, true, (62113/200000)⟩, ⟨347, true, (289781/1000000)⟩, ⟨123, true, (133207/500000)⟩, ⟨178, true, (95283/500000)⟩, ⟨345, true, (154141/1000000)⟩, ⟨578, true, (177559/1000000)⟩, ⟨47, true, (23963/100000)⟩, ⟨346, true, (164447/1000000)⟩, ⟨134, true, (26153/50000)⟩, ⟨69, true, (161337/500000)⟩, ⟨13, false, (274521/500000)⟩, ⟨67, true, (165649/1000000)⟩, ⟨56, true, (249929/1000000)⟩, ⟨26, true, (24913/200000)⟩, ⟨126, true, (99067/500000)⟩, ⟨269, true, (100579/500000)⟩, ⟨589, true, (93331/500000)⟩, ⟨678, true, (87997/500000)⟩, ⟨169, true, (186529/1000000)⟩, ⟨167, true, (142611/1000000)⟩, ⟨579, true, (19289/200000)⟩, ⟨179, true, (11817/100000)⟩, ⟨279, true, (36077/200000)⟩, ⟨479, true, (116193/1000000)⟩, ⟨79, true, (13233/62500)⟩, ⟨568, true, (67231/250000)⟩, ⟨468, true, (79967/500000)⟩, ⟨268, true, (72713/500000)⟩, ⟨17, true, (180137/1000000)⟩, ⟨16, true, (199947/1000000)⟩, ⟨357, true, (105207/500000)⟩, ⟨489, true, (94379/500000)⟩, ⟨248, true, (185771/1000000)⟩, ⟨36, true, (72831/500000)⟩, ⟨145, true, (156051/500000)⟩, ⟨389, true, (215591/500000)⟩, ⟨245, true, (402009/1000000)⟩, ⟨237, true, (339329/1000000)⟩, ⟨135, true, (178711/250000)⟩, ⟨249, true, (714043/1000000)⟩, ⟨278, false, (290249/500000)⟩, ⟨457, true, (63051/500000)⟩, ⟨456, true, (216009/1000000)⟩, ⟨467, true, (169749/1000000)⟩, ⟨267, true, (114193/1000000)⟩, ⟨567, true, (57497/500000)⟩, ⟨689, true, (176891/500000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨139, false, (150288065009/250000000000)⟩, ⟨138, false, (585223041561/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨34, false, (71085618047/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 39, 45, 46, 49, 51, 57, 59, 63, 67, 70, 73, 75, 76, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 33, [78, 75, 27], ⟨48, true, (172967/500000)⟩⟩, ⟨.polynomial 35, [78, 30, 64], ⟨15, true, (366137/1000000)⟩⟩, ⟨.polynomial 100, [15, 77, 28], ⟨58, true, (611853/1000000)⟩⟩, ⟨.polynomial 36, [33, 78, 65], ⟨18, true, (385947/1000000)⟩⟩, ⟨.polynomial 101, [16, 79, 22], ⟨78, true, (434643/1000000)⟩⟩, ⟨.polynomial 117, [80, 15, 52], ⟨89, true, (48091/62500)⟩⟩, ⟨.polynomial 117, [81, 16, 61], ⟨689, false, (45553/100000)⟩⟩, ⟨.polynomial 37, [32, 62, 67], ⟨78, false, (141619/250000)⟩⟩]
def state57 : List Endpoint := [⟨78, false, (141619/250000)⟩, ⟨689, false, (45553/100000)⟩, ⟨89, true, (48091/62500)⟩, ⟨78, true, (434643/1000000)⟩, ⟨18, true, (385947/1000000)⟩, ⟨58, true, (611853/1000000)⟩, ⟨15, true, (366137/1000000)⟩, ⟨48, true, (172967/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 43, [53, 36, 26], ⟨278, true, (435613/1000000)⟩⟩, ⟨.polynomial 46, [79, 78, 29], ⟨137, true, (328611/1000000)⟩⟩, ⟨.polynomial 47, [80, 78, 29], ⟨139, true, (372529/1000000)⟩⟩, ⟨.polynomial 50, [55, 35, 72], ⟨469, true, (189471/500000)⟩⟩, ⟨.polynomial 138, [75, 18, 16], ⟨158, true, (3689/8000)⟩⟩, ⟨.polynomial 139, [59, 34, 74], ⟨569, true, (304439/1000000)⟩⟩, ⟨.polynomial 51, [18, 36, 74], ⟨189, true, (50217/125000)⟩⟩, ⟨.polynomial 52, [76, 8, 75], ⟨678, false, (26953/100000)⟩⟩]
def state58 : List Endpoint := [⟨678, false, (26953/100000)⟩, ⟨189, true, (50217/125000)⟩, ⟨569, true, (304439/1000000)⟩, ⟨158, true, (3689/8000)⟩, ⟨469, true, (189471/500000)⟩, ⟨139, true, (372529/1000000)⟩, ⟨137, true, (328611/1000000)⟩, ⟨278, true, (435613/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 52, [34, 77, 76], ⟨689, true, (180997/500000)⟩⟩, ⟨.polynomial 56, [15], ⟨13, true, (366137/1000000)⟩⟩, ⟨.polynomial 56, [29], ⟨15, false, (274521/500000)⟩⟩, ⟨.polynomial 57, [54], ⟨134, false, (343949/500000)⟩⟩, ⟨.polynomial 57, [29], ⟨145, false, (23847/50000)⟩⟩, ⟨.polynomial 58, [26], ⟨135, false, (845859/1000000)⟩⟩, ⟨.polynomial 58, [61], ⟨345, false, (71289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 31, 101, 57, 100, 54, 65], ⟨567, true, (14393/125000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (14393/125000)⟩, ⟨345, false, (71289/250000)⟩, ⟨135, false, (845859/1000000)⟩, ⟨145, false, (23847/50000)⟩, ⟨134, false, (343949/500000)⟩, ⟨15, false, (274521/500000)⟩, ⟨13, true, (366137/1000000)⟩, ⟨689, true, (180997/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 32, 102, 58, 53, 14, 88], ⟨167, true, (71991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [6, 88, 54, 102, 39, 97, 40], ⟨267, true, (58077/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [7, 89, 55, 103, 105, 65], ⟨357, true, (223229/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [8, 90, 56, 104, 24, 14], ⟨578, true, (181747/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [84, 49, 53, 105, 29, 65, 68], ⟨247, true, (100303/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [85, 50, 54, 106, 107, 72, 17], ⟨467, true, (88439/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [22, 48, 105, 42, 111, 68, 104], ⟨236, true, (417/3125)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [86, 14, 41, 106, 86], ⟨68, false, (23317/125000)⟩⟩]
def state60 : List Endpoint := [⟨68, false, (23317/125000)⟩, ⟨236, true, (417/3125)⟩, ⟨467, true, (88439/500000)⟩, ⟨247, true, (100303/250000)⟩, ⟨578, true, (181747/1000000)⟩, ⟨357, true, (223229/1000000)⟩, ⟨267, true, (58077/500000)⟩, ⟨167, true, (71991/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [87, 15, 42, 107, 87], ⟨69, false, (41621/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [88, 16, 43, 108, 32, 65], ⟨468, true, (10243/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [89, 17, 44, 109, 31, 51], ⟨568, true, (274157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, true⟩, [90, 18, 45, 110, 111, 20], ⟨169, true, (46859/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [91, 96, 61, 31, 18, 88, 87], ⟨137, false, (19761/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 25, 53, 110, 111, 108, 73], ⟨368, true, (129437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [92, 62, 61, 9, 112, 109, 74], ⟨378, true, (62549/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [80, 57, 67, 13, 80], ⟨268, false, (5767/20000)⟩⟩]
def state61 : List Endpoint := [⟨268, false, (5767/20000)⟩, ⟨378, true, (62549/250000)⟩, ⟨368, true, (129437/1000000)⟩, ⟨137, false, (19761/40000)⟩, ⟨169, true, (46859/250000)⟩, ⟨568, true, (274157/1000000)⟩, ⟨468, true, (10243/62500)⟩, ⟨69, false, (41621/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨268, false, (5767/20000)⟩, ⟨378, true, (62549/250000)⟩, ⟨368, true, (129437/1000000)⟩, ⟨137, false, (19761/40000)⟩, ⟨169, true, (46859/250000)⟩, ⟨568, true, (274157/1000000)⟩, ⟨468, true, (10243/62500)⟩, ⟨69, false, (41621/100000)⟩, ⟨68, false, (23317/125000)⟩, ⟨236, true, (417/3125)⟩, ⟨467, true, (88439/500000)⟩, ⟨247, true, (100303/250000)⟩, ⟨578, true, (181747/1000000)⟩, ⟨357, true, (223229/1000000)⟩, ⟨267, true, (58077/500000)⟩, ⟨167, true, (71991/500000)⟩, ⟨567, true, (14393/125000)⟩, ⟨345, false, (71289/250000)⟩, ⟨135, false, (845859/1000000)⟩, ⟨145, false, (23847/50000)⟩, ⟨134, false, (343949/500000)⟩, ⟨15, false, (274521/500000)⟩, ⟨13, true, (366137/1000000)⟩, ⟨689, true, (180997/500000)⟩, ⟨678, false, (26953/100000)⟩, ⟨189, true, (50217/125000)⟩, ⟨569, true, (304439/1000000)⟩, ⟨139, true, (372529/1000000)⟩, ⟨137, true, (328611/1000000)⟩, ⟨278, true, (435613/1000000)⟩, ⟨689, false, (45553/100000)⟩, ⟨89, true, (48091/62500)⟩, ⟨18, true, (385947/1000000)⟩, ⟨15, true, (366137/1000000)⟩, ⟨48, true, (172967/500000)⟩, ⟨34, true, (403109/1000000)⟩, ⟨24, true, (62113/200000)⟩, ⟨347, true, (289781/1000000)⟩, ⟨123, true, (133207/500000)⟩, ⟨178, true, (95283/500000)⟩, ⟨345, true, (154141/1000000)⟩, ⟨47, true, (23963/100000)⟩, ⟨134, true, (26153/50000)⟩, ⟨69, true, (161337/500000)⟩, ⟨56, true, (249929/1000000)⟩, ⟨26, true, (24913/200000)⟩, ⟨269, true, (100579/500000)⟩, ⟨589, true, (93331/500000)⟩, ⟨678, true, (87997/500000)⟩, ⟨279, true, (36077/200000)⟩, ⟨268, true, (72713/500000)⟩, ⟨489, true, (94379/500000)⟩, ⟨248, true, (185771/1000000)⟩, ⟨245, true, (402009/1000000)⟩, ⟨249, true, (714043/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨149, false, (3847387511/8000000000)⟩, ⟨389, false, (9395565343/15625000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 50, 53, 54, 56, 57, 58, 63, 68, 72, 73, 77, 80, 88, 89, 90, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 23, 46, 50, 53, 70, 69], ⟨456, true, (44519/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 65, 50, 30, 54, 71, 70], ⟨457, true, (63147/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [60, 66, 51, 31, 56, 53], ⟨479, true, (58191/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [21, 70, 31, 16, 25, 36], ⟨17, true, (182497/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [61, 68, 75, 5, 31, 29], ⟨179, true, (29937/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 72, 73, 3, 40, 88, 27], ⟨37, true, (419539/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [62, 1, 3, 74, 40, 38, 37], ⟨78, true, (109379/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [37, 71, 72, 55, 89, 41, 69], ⟨47, false, (398019/1000000)⟩⟩]
def state62 : List Endpoint := [⟨47, false, (398019/1000000)⟩, ⟨78, true, (109379/250000)⟩, ⟨37, true, (419539/1000000)⟩, ⟨179, true, (29937/250000)⟩, ⟨17, true, (182497/1000000)⟩, ⟨479, true, (58191/500000)⟩, ⟨457, true, (63147/500000)⟩, ⟨456, true, (44519/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [38, 72, 73, 56, 87, 15], ⟨67, false, (227279/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [39, 73, 74, 57, 17, 69], ⟨78, false, (553561/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [40, 74, 75, 58, 53, 41], ⟨79, true, (111483/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [41, 75, 76, 59, 11, 69], ⟨278, false, (284789/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [42, 76, 77, 60, 38, 59], ⟨579, true, (50131/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [43, 77, 78, 61, 79, 68], ⟨178, false, (345063/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [44, 78, 79, 62, 18, 39], ⟨179, true, (30071/250000)⟩⟩, ⟨.polynomial 60, [29, 80], ⟨249, true, (179001/250000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (179001/250000)⟩, ⟨179, true, (30071/250000)⟩, ⟨178, false, (345063/1000000)⟩, ⟨579, true, (50131/500000)⟩, ⟨278, false, (284789/500000)⟩, ⟨79, true, (111483/500000)⟩, ⟨78, false, (553561/1000000)⟩, ⟨67, false, (227279/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 62, [89, 32], ⟨135, true, (357497/500000)⟩⟩, ⟨.polynomial 65, [99, 96, 23], ⟨48, true, (5467/15625)⟩⟩, ⟨.polynomial 104, [59, 7, 15], ⟨49, true, (289489/500000)⟩⟩, ⟨.polynomial 66, [100, 15, 86], ⟨15, true, (368497/1000000)⟩⟩, ⟨.polynomial 105, [64, 99, 25], ⟨58, true, (308543/500000)⟩⟩, ⟨.polynomial 140, [100, 64, 44], ⟨89, true, (194417/250000)⟩⟩, ⟨.polynomial 67, [31, 36, 95], ⟨237, true, (171297/500000)⟩⟩, ⟨.polynomial 68, [32, 69, 95], ⟨239, true, (213799/500000)⟩⟩]
def state64 : List Endpoint := [⟨239, true, (213799/500000)⟩, ⟨237, true, (171297/500000)⟩, ⟨89, true, (194417/250000)⟩, ⟨58, true, (308543/500000)⟩, ⟨15, true, (368497/1000000)⟩, ⟨49, true, (289489/500000)⟩, ⟨48, true, (5467/15625)⟩, ⟨135, true, (357497/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 1, [101, 100, 23], ⟨245, true, (81719/200000)⟩⟩, ⟨.polynomial 141, [39, 75, 73], ⟨278, true, (218787/500000)⟩⟩, ⟨.polynomial 2, [63, 97, 23], ⟨349, true, (499163/1000000)⟩⟩, ⟨.polynomial 70, [101, 100, 42], ⟨137, true, (164991/500000)⟩⟩, ⟨.polynomial 71, [102, 30, 94], ⟨138, true, (315437/1000000)⟩⟩, ⟨.polynomial 72, [103, 101, 33], ⟨139, true, (93359/250000)⟩⟩, ⟨.polynomial 3, [31, 101, 94], ⟨389, true, (109049/250000)⟩⟩, ⟨.polynomial 73, [29, 99, 98], ⟨145, true, (156147/500000)⟩⟩]
def state65 : List Endpoint := [⟨145, true, (156147/500000)⟩, ⟨389, true, (109049/250000)⟩, ⟨139, true, (93359/250000)⟩, ⟨138, true, (315437/1000000)⟩, ⟨137, true, (164991/500000)⟩, ⟨349, true, (499163/1000000)⟩, ⟨278, true, (218787/500000)⟩, ⟨245, true, (81719/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨145, true, (156147/500000)⟩, ⟨389, true, (109049/250000)⟩, ⟨139, true, (93359/250000)⟩, ⟨138, true, (315437/1000000)⟩, ⟨137, true, (164991/500000)⟩, ⟨349, true, (499163/1000000)⟩, ⟨278, true, (218787/500000)⟩, ⟨245, true, (81719/200000)⟩, ⟨239, true, (213799/500000)⟩, ⟨237, true, (171297/500000)⟩, ⟨89, true, (194417/250000)⟩, ⟨58, true, (308543/500000)⟩, ⟨15, true, (368497/1000000)⟩, ⟨49, true, (289489/500000)⟩, ⟨48, true, (5467/15625)⟩, ⟨135, true, (357497/500000)⟩, ⟨249, true, (179001/250000)⟩, ⟨179, true, (30071/250000)⟩, ⟨178, false, (345063/1000000)⟩, ⟨579, true, (50131/500000)⟩, ⟨278, false, (284789/500000)⟩, ⟨78, false, (553561/1000000)⟩, ⟨67, false, (227279/1000000)⟩, ⟨47, false, (398019/1000000)⟩, ⟨78, true, (109379/250000)⟩, ⟨37, true, (419539/1000000)⟩, ⟨479, true, (58191/500000)⟩, ⟨457, true, (63147/500000)⟩, ⟨456, true, (44519/200000)⟩, ⟨137, false, (19761/40000)⟩, ⟨69, false, (41621/100000)⟩, ⟨236, true, (417/3125)⟩, ⟨467, true, (88439/500000)⟩, ⟨247, true, (100303/250000)⟩, ⟨578, true, (181747/1000000)⟩, ⟨267, true, (58077/500000)⟩, ⟨567, true, (14393/125000)⟩, ⟨345, false, (71289/250000)⟩, ⟨135, false, (845859/1000000)⟩, ⟨134, false, (343949/500000)⟩, ⟨15, false, (274521/500000)⟩, ⟨13, true, (366137/1000000)⟩, ⟨689, true, (180997/500000)⟩, ⟨678, false, (26953/100000)⟩, ⟨689, false, (45553/100000)⟩, ⟨24, true, (62113/200000)⟩, ⟨347, true, (289781/1000000)⟩, ⟨123, true, (133207/500000)⟩, ⟨178, true, (95283/500000)⟩, ⟨345, true, (154141/1000000)⟩, ⟨134, true, (26153/50000)⟩, ⟨69, true, (161337/500000)⟩, ⟨56, true, (249929/1000000)⟩, ⟨26, true, (24913/200000)⟩, ⟨248, true, (185771/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 35, 39, 41, 42, 43, 44, 46, 48, 49, 50, 52, 53, 54, 55, 56, 62, 68, 69, 70, 71, 72, 74, 75, 76, 77, 84, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [32, 26, 63], ⟨469, true, (19313/50000)⟩⟩, ⟨.polynomial 142, [66, 35, 49], ⟨158, true, (465313/1000000)⟩⟩, ⟨.polynomial 119, [38, 21, 65], ⟨569, true, (154203/500000)⟩⟩, ⟨.polynomial 106, [51, 20, 65], ⟨189, true, (8077/20000)⟩⟩, ⟨.polynomial 107, [13, 58, 80, 37, 24], ⟨234, true, (5539/31250)⟩⟩, ⟨.polynomial 109, [46, 76, 30, 77, 34], ⟨36, true, (147903/1000000)⟩⟩, ⟨.polynomial 79, [55, 9, 79, 21, 45], ⟨358, true, (10459/62500)⟩⟩, ⟨.polynomial 129, [52, 74, 20, 14, 64], ⟨45, true, (153769/500000)⟩⟩]
def state66 : List Endpoint := [⟨45, true, (153769/500000)⟩, ⟨358, true, (10459/62500)⟩, ⟨36, true, (147903/1000000)⟩, ⟨234, true, (5539/31250)⟩, ⟨189, true, (8077/20000)⟩, ⟨569, true, (154203/500000)⟩, ⟨158, true, (465313/1000000)⟩, ⟨469, true, (19313/50000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 11, [58, 76, 81, 8, 45], ⟨148, true, (6811/25000)⟩⟩, ⟨.polynomial 80, [82, 76, 14, 77, 46], ⟨489, true, (96563/500000)⟩⟩, ⟨.polynomial 143, [89, 8, 21, 75, 50], ⟨578, true, (183343/1000000)⟩⟩, ⟨.polynomial 83, [52, 76, 23, 15, 49], ⟨17, true, (184011/1000000)⟩⟩, ⟨.polynomial 130, [65, 75, 63, 47, 34], ⟨269, true, (215877/1000000)⟩⟩, ⟨.polynomial 113, [66, 55, 90, 0, 43], ⟨268, true, (6263/40000)⟩⟩, ⟨.polynomial 121, [94, 56, 91, 13, 44], ⟨468, true, (167193/1000000)⟩⟩, ⟨.polynomial 122, [67, 57, 92, 12, 45], ⟨568, true, (71571/250000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (71571/250000)⟩, ⟨468, true, (167193/1000000)⟩, ⟨268, true, (6263/40000)⟩, ⟨269, true, (215877/1000000)⟩, ⟨17, true, (184011/1000000)⟩, ⟨578, true, (183343/1000000)⟩, ⟨489, true, (96563/500000)⟩, ⟨148, true, (6811/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 144, [51, 78, 22, 79, 59], ⟨279, true, (191061/1000000)⟩⟩, ⟨.polynomial 145, [53, 79, 6, 80, 60], ⟨579, true, (102991/1000000)⟩⟩, ⟨.polynomial 146, [96, 60, 69, 14, 76], ⟨169, true, (188219/1000000)⟩⟩, ⟨.polynomial 131, [70, 81, 29, 82, 63], ⟨79, true, (224643/1000000)⟩⟩, ⟨.polynomial 18, [36, 82, 3, 10, 76], ⟨479, true, (23979/200000)⟩⟩, ⟨.polynomial 147, [2, 83, 17, 84, 65], ⟨179, true, (967/8000)⟩⟩, ⟨.polynomial 134, [94, 101, 93, 34, 26, 74, 83], ⟨167, true, (29257/200000)⟩⟩, ⟨.polynomial 21, [85, 75, 65, 102, 86, 34, 82], ⟨678, true, (22767/125000)⟩⟩]
def state68 : List Endpoint := [⟨678, true, (22767/125000)⟩, ⟨167, true, (29257/200000)⟩, ⟨179, true, (967/8000)⟩, ⟨479, true, (23979/200000)⟩, ⟨79, true, (224643/1000000)⟩, ⟨169, true, (188219/1000000)⟩, ⟨579, true, (102991/1000000)⟩, ⟨279, true, (191061/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 88, [73, 12, 24, 49, 74, 103, 62], ⟨47, true, (15371/62500)⟩⟩, ⟨.polynomial 135, [93, 5, 15, 104, 92, 49, 48], ⟨589, true, (199843/1000000)⟩⟩, ⟨.polynomial 90, [41, 79, 38, 57, 67, 100, 87], ⟨126, true, (200993/1000000)⟩⟩, ⟨.polynomial 124, [72, 99, 102, 68, 107, 74, 66], ⟨26, true, (7969/62500)⟩⟩, ⟨.polynomial 91, [20, 100, 56, 69, 108, 43, 67], ⟨56, true, (256717/1000000)⟩⟩, ⟨.polynomial 115, [109, 33, 61, 70, 4, 101, 68], ⟨67, true, (34401/200000)⟩⟩, ⟨.polynomial 92, [60, 69, 110, 32, 43, 102, 29], ⟨13, false, (127981/250000)⟩⟩, ⟨.polynomial 92, [111, 33, 30, 72, 44, 103, 70], ⟨69, true, (334349/1000000)⟩⟩]
def state69 : List Endpoint := [⟨69, true, (334349/1000000)⟩, ⟨13, false, (127981/250000)⟩, ⟨67, true, (34401/200000)⟩, ⟨56, true, (256717/1000000)⟩, ⟨26, true, (7969/62500)⟩, ⟨126, true, (200993/1000000)⟩, ⟨589, true, (199843/1000000)⟩, ⟨47, true, (15371/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨69, true, (334349/1000000)⟩, ⟨13, false, (127981/250000)⟩, ⟨67, true, (34401/200000)⟩, ⟨56, true, (256717/1000000)⟩, ⟨26, true, (7969/62500)⟩, ⟨126, true, (200993/1000000)⟩, ⟨589, true, (199843/1000000)⟩, ⟨678, true, (22767/125000)⟩, ⟨167, true, (29257/200000)⟩, ⟨179, true, (967/8000)⟩, ⟨479, true, (23979/200000)⟩, ⟨79, true, (224643/1000000)⟩, ⟨579, true, (102991/1000000)⟩, ⟨279, true, (191061/1000000)⟩, ⟨568, true, (71571/250000)⟩, ⟨468, true, (167193/1000000)⟩, ⟨268, true, (6263/40000)⟩, ⟨269, true, (215877/1000000)⟩, ⟨17, true, (184011/1000000)⟩, ⟨489, true, (96563/500000)⟩, ⟨148, true, (6811/25000)⟩, ⟨358, true, (10459/62500)⟩, ⟨36, true, (147903/1000000)⟩, ⟨234, true, (5539/31250)⟩, ⟨469, true, (19313/50000)⟩, ⟨145, true, (156147/500000)⟩, ⟨389, true, (109049/250000)⟩, ⟨139, true, (93359/250000)⟩, ⟨137, true, (164991/500000)⟩, ⟨245, true, (81719/200000)⟩, ⟨239, true, (213799/500000)⟩, ⟨237, true, (171297/500000)⟩, ⟨89, true, (194417/250000)⟩, ⟨15, true, (368497/1000000)⟩, ⟨49, true, (289489/500000)⟩, ⟨48, true, (5467/15625)⟩, ⟨135, true, (357497/500000)⟩, ⟨249, true, (179001/250000)⟩, ⟨178, false, (345063/1000000)⟩, ⟨278, false, (284789/500000)⟩, ⟨78, false, (553561/1000000)⟩, ⟨67, false, (227279/1000000)⟩, ⟨457, true, (63147/500000)⟩, ⟨456, true, (44519/200000)⟩, ⟨69, false, (41621/100000)⟩, ⟨467, true, (88439/500000)⟩, ⟨247, true, (100303/250000)⟩, ⟨267, true, (58077/500000)⟩, ⟨345, false, (71289/250000)⟩, ⟨135, false, (845859/1000000)⟩, ⟨13, true, (366137/1000000)⟩, ⟨689, true, (180997/500000)⟩, ⟨347, true, (289781/1000000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨49, false, (103017428141/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 31, 32, 33, 34, 36, 39, 40, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 59, 60, 62, 64, 65, 67, 69, 70, 73, 74, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 92, [78, 27, 24, 50, 34, 70, 44], ⟨134, true, (276301/500000)⟩⟩, ⟨.polynomial 125, [75, 25, 27, 74, 31, 16, 55], ⟨346, true, (85721/500000)⟩⟩, ⟨.polynomial 126, [81, 66, 35, 54, 52, 44, 51], ⟨47, true, (247211/1000000)⟩⟩, ⟨.polynomial 136, [38, 15, 22, 80, 35, 45, 61], ⟨578, true, (18469/100000)⟩⟩, ⟨.polynomial 95, [70, 32, 25, 68, 75, 67, 42], ⟨345, true, (79551/500000)⟩⟩, ⟨.polynomial 95, [71, 33, 26, 69, 76, 68, 53], ⟨178, true, (192527/1000000)⟩⟩, ⟨.polynomial 137, [87, 14, 56, 53, 86, 75, 47], ⟨123, true, (285031/1000000)⟩⟩, ⟨.polynomial 97, [30, 67, 53, 33, 38, 26, 61], ⟨347, true, (298507/1000000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (298507/1000000)⟩, ⟨123, true, (285031/1000000)⟩, ⟨178, true, (192527/1000000)⟩, ⟨345, true, (79551/500000)⟩, ⟨578, true, (18469/100000)⟩, ⟨47, true, (247211/1000000)⟩, ⟨346, true, (85721/500000)⟩, ⟨134, true, (276301/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 127, [12, 86, 81], ⟨24, true, (9797/31250)⟩⟩, ⟨.polynomial 98, [31, 87, 7], ⟨34, true, (82469/200000)⟩⟩, ⟨.polynomial 33, [88, 85, 25], ⟨48, true, (353193/1000000)⟩⟩, ⟨.polynomial 35, [88, 29, 74], ⟨15, true, (370011/1000000)⟩⟩, ⟨.polynomial 148, [15, 89, 53], ⟨567, true, (61219/500000)⟩⟩, ⟨.polynomial 100, [16, 88, 27], ⟨58, true, (636001/1000000)⟩⟩, ⟨.polynomial 117, [89, 14, 65], ⟨89, true, (789343/1000000)⟩⟩, ⟨.polynomial 117, [90, 15, 71], ⟨689, false, (88771/200000)⟩⟩]
def state71 : List Endpoint := [⟨689, false, (88771/200000)⟩, ⟨89, true, (789343/1000000)⟩, ⟨58, true, (636001/1000000)⟩, ⟨567, true, (61219/500000)⟩, ⟨15, true, (370011/1000000)⟩, ⟨48, true, (353193/1000000)⟩, ⟨34, true, (82469/200000)⟩, ⟨24, true, (9797/31250)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 43, [63, 32, 23], ⟨278, true, (90973/200000)⟩⟩, ⟨.polynomial 44, [0, 30, 77], ⟨289, true, (369463/500000)⟩⟩, ⟨.polynomial 46, [88, 87, 26], ⟨137, true, (66457/200000)⟩⟩, ⟨.polynomial 50, [64, 29, 80], ⟨469, true, (389773/1000000)⟩⟩, ⟨.polynomial 138, [83, 16, 14], ⟨158, true, (470217/1000000)⟩⟩, ⟨.polynomial 51, [15, 30, 81], ⟨189, true, (203201/500000)⟩⟩, ⟨.polynomial 52, [83, 6, 82], ⟨678, false, (51571/200000)⟩⟩, ⟨.polynomial 52, [30, 84, 83], ⟨689, true, (46017/125000)⟩⟩]
def state72 : List Endpoint := [⟨689, true, (46017/125000)⟩, ⟨678, false, (51571/200000)⟩, ⟨189, true, (203201/500000)⟩, ⟨158, true, (470217/1000000)⟩, ⟨469, true, (389773/1000000)⟩, ⟨137, true, (66457/200000)⟩, ⟨289, true, (369463/500000)⟩, ⟨278, true, (90973/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 56, [12], ⟨13, true, (370011/1000000)⟩⟩, ⟨.polynomial 56, [26], ⟨15, false, (127981/250000)⟩⟩, ⟨.polynomial 57, [51], ⟨134, false, (343853/500000)⟩⟩, ⟨.polynomial 57, [26], ⟨145, false, (223699/500000)⟩⟩, ⟨.polynomial 58, [23], ⟨135, false, (420449/500000)⟩⟩, ⟨.polynomial 58, [65], ⟨345, false, (142503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [4, 93, 48, 107, 34, 102, 35], ⟨267, true, (118887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [5, 94, 49, 108, 110, 67], ⟨357, true, (119721/500000)⟩⟩]
def state73 : List Endpoint := [⟨357, true, (119721/500000)⟩, ⟨267, true, (118887/1000000)⟩, ⟨345, false, (142503/500000)⟩, ⟨135, false, (420449/500000)⟩, ⟨145, false, (223699/500000)⟩, ⟨134, false, (343853/500000)⟩, ⟨15, false, (127981/250000)⟩, ⟨13, true, (370011/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨357, true, (119721/500000)⟩, ⟨267, true, (118887/1000000)⟩, ⟨345, false, (142503/500000)⟩, ⟨135, false, (420449/500000)⟩, ⟨145, false, (223699/500000)⟩, ⟨134, false, (343853/500000)⟩, ⟨15, false, (127981/250000)⟩, ⟨13, true, (370011/1000000)⟩, ⟨689, true, (46017/125000)⟩, ⟨678, false, (51571/200000)⟩, ⟨189, true, (203201/500000)⟩, ⟨158, true, (470217/1000000)⟩, ⟨469, true, (389773/1000000)⟩, ⟨137, true, (66457/200000)⟩, ⟨289, true, (369463/500000)⟩, ⟨278, true, (90973/200000)⟩, ⟨689, false, (88771/200000)⟩, ⟨89, true, (789343/1000000)⟩, ⟨58, true, (636001/1000000)⟩, ⟨567, true, (61219/500000)⟩, ⟨15, true, (370011/1000000)⟩, ⟨48, true, (353193/1000000)⟩, ⟨34, true, (82469/200000)⟩, ⟨24, true, (9797/31250)⟩, ⟨347, true, (298507/1000000)⟩, ⟨123, true, (285031/1000000)⟩, ⟨178, true, (192527/1000000)⟩, ⟨345, true, (79551/500000)⟩, ⟨47, true, (247211/1000000)⟩, ⟨134, true, (276301/500000)⟩, ⟨69, true, (334349/1000000)⟩, ⟨67, true, (34401/200000)⟩, ⟨56, true, (256717/1000000)⟩, ⟨26, true, (7969/62500)⟩, ⟨589, true, (199843/1000000)⟩, ⟨678, true, (22767/125000)⟩, ⟨479, true, (23979/200000)⟩, ⟨79, true, (224643/1000000)⟩, ⟨579, true, (102991/1000000)⟩, ⟨279, true, (191061/1000000)⟩, ⟨268, true, (6263/40000)⟩, ⟨269, true, (215877/1000000)⟩, ⟨17, true, (184011/1000000)⟩, ⟨489, true, (96563/500000)⟩, ⟨148, true, (6811/25000)⟩, ⟨389, true, (109049/250000)⟩, ⟨245, true, (81719/200000)⟩, ⟨237, true, (171297/500000)⟩, ⟨249, true, (179001/250000)⟩, ⟨278, false, (284789/500000)⟩, ⟨78, false, (553561/1000000)⟩, ⟨456, true, (44519/200000)⟩, ⟨189, false, (615276384259/1000000000000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨249, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (603033/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 35, 36, 38, 39, 42, 43, 44, 45, 48, 49, 50, 51, 52, 58, 61, 63, 69, 71, 72, 75, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [6, 61, 42, 75, 7, 3], ⟨137, false, (58519/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [7, 62, 43, 76, 22, 65, 45], ⟨478, true, (172867/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [8, 63, 44, 77, 20, 13], ⟨578, true, (200963/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [59, 41, 40, 78, 26, 49, 51], ⟨247, true, (407193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [60, 42, 41, 79, 80, 55, 16], ⟨467, true, (45843/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [55, 40, 78, 36, 84, 52, 77], ⟨236, true, (33733/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [61, 14, 36, 79, 61], ⟨69, false, (102517/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [62, 15, 37, 80, 25, 41], ⟨568, true, (290081/1000000)⟩⟩]
def state74 : List Endpoint := [⟨568, true, (290081/1000000)⟩, ⟨69, false, (102517/250000)⟩, ⟨236, true, (33733/250000)⟩, ⟨467, true, (45843/250000)⟩, ⟨247, true, (407193/1000000)⟩, ⟨578, true, (200963/1000000)⟩, ⟨478, true, (172867/1000000)⟩, ⟨137, false, (58519/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 1,9, true⟩, [63, 16, 38, 81, 82, 18], ⟨169, true, (97633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 21, 50, 80, 81, 78, 54], ⟨368, true, (129977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 46, 49, 6, 82, 79, 55], ⟨378, true, (31863/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [60, 46, 51, 12, 60], ⟨268, false, (53711/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [65, 20, 53, 52, 65], ⟨269, false, (5288/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 21, 54, 53, 59, 77, 76], ⟨456, true, (227603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 72, 53, 29, 60, 78, 77], ⟨457, true, (31751/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 76, 28, 15, 22, 35], ⟨17, true, (187133/1000000)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (187133/1000000)⟩, ⟨457, true, (31751/250000)⟩, ⟨456, true, (227603/1000000)⟩, ⟨269, false, (5288/15625)⟩, ⟨268, false, (53711/200000)⟩, ⟨378, true, (31863/125000)⟩, ⟨368, true, (129977/1000000)⟩, ⟨169, true, (97633/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 77, 78, 1, 38, 93, 23], ⟨37, true, (26703/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [33, 75, 76, 52, 90, 10], ⟨67, false, (218741/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [34, 76, 77, 53, 48, 35], ⟨79, true, (58861/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [35, 77, 78, 54, 7, 72], ⟨278, false, (139427/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [36, 78, 79, 55, 61, 34], ⟨279, true, (200057/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,9, false⟩, [37, 79, 80, 56, 33, 64], ⟨479, true, (122133/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [38, 80, 81, 57, 82, 74], ⟨178, false, (84489/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [39, 81, 82, 58, 14, 33], ⟨179, true, (63033/500000)⟩⟩]
def state76 : List Endpoint := [⟨179, true, (63033/500000)⟩, ⟨178, false, (84489/250000)⟩, ⟨479, true, (122133/1000000)⟩, ⟨279, true, (200057/1000000)⟩, ⟨278, false, (139427/250000)⟩, ⟨79, true, (58861/250000)⟩, ⟨67, false, (218741/1000000)⟩, ⟨37, true, (26703/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨179, true, (63033/500000)⟩, ⟨178, false, (84489/250000)⟩, ⟨479, true, (122133/1000000)⟩, ⟨279, true, (200057/1000000)⟩, ⟨278, false, (139427/250000)⟩, ⟨79, true, (58861/250000)⟩, ⟨67, false, (218741/1000000)⟩, ⟨37, true, (26703/62500)⟩, ⟨17, true, (187133/1000000)⟩, ⟨457, true, (31751/250000)⟩, ⟨456, true, (227603/1000000)⟩, ⟨269, false, (5288/15625)⟩, ⟨378, true, (31863/125000)⟩, ⟨368, true, (129977/1000000)⟩, ⟨169, true, (97633/500000)⟩, ⟨568, true, (290081/1000000)⟩, ⟨69, false, (102517/250000)⟩, ⟨236, true, (33733/250000)⟩, ⟨467, true, (45843/250000)⟩, ⟨247, true, (407193/1000000)⟩, ⟨578, true, (200963/1000000)⟩, ⟨478, true, (172867/1000000)⟩, ⟨137, false, (58519/125000)⟩, ⟨267, true, (118887/1000000)⟩, ⟨345, false, (142503/500000)⟩, ⟨135, false, (420449/500000)⟩, ⟨134, false, (343853/500000)⟩, ⟨15, false, (127981/250000)⟩, ⟨13, true, (370011/1000000)⟩, ⟨689, true, (46017/125000)⟩, ⟨678, false, (51571/200000)⟩, ⟨137, true, (66457/200000)⟩, ⟨689, false, (88771/200000)⟩, ⟨567, true, (61219/500000)⟩, ⟨24, true, (9797/31250)⟩, ⟨347, true, (298507/1000000)⟩, ⟨123, true, (285031/1000000)⟩, ⟨178, true, (192527/1000000)⟩, ⟨345, true, (79551/500000)⟩, ⟨47, true, (247211/1000000)⟩, ⟨134, true, (276301/500000)⟩, ⟨69, true, (334349/1000000)⟩, ⟨56, true, (256717/1000000)⟩, ⟨26, true, (7969/62500)⟩, ⟨678, true, (22767/125000)⟩, ⟨268, true, (6263/40000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 37, 40, 43, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 64, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 62, [59, 33], ⟨135, true, (45143/62500)⟩⟩, ⟨.polynomial 104, [40, 6, 3], ⟨49, true, (151197/250000)⟩⟩, ⟨.polynomial 66, [69, 10, 55], ⟨15, true, (373133/1000000)⟩⟩, ⟨.polynomial 105, [45, 68, 18], ⟨58, true, (319899/500000)⟩⟩, ⟨.polynomial 140, [69, 45, 33], ⟨89, true, (159097/200000)⟩⟩, ⟨.polynomial 67, [22, 28, 64], ⟨237, true, (346819/1000000)⟩⟩, ⟨.polynomial 1, [69, 68, 16], ⟨245, true, (413603/1000000)⟩⟩, ⟨.polynomial 141, [30, 52, 51], ⟨278, true, (228799/500000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (228799/500000)⟩, ⟨245, true, (413603/1000000)⟩, ⟨237, true, (346819/1000000)⟩, ⟨89, true, (159097/200000)⟩, ⟨58, true, (319899/500000)⟩, ⟨15, true, (373133/1000000)⟩, ⟨49, true, (151197/250000)⟩, ⟨135, true, (45143/62500)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 2, [43, 65, 10], ⟨349, true, (12841/25000)⟩⟩, ⟨.polynomial 71, [69, 22, 61], ⟨138, true, (315977/1000000)⟩⟩, ⟨.polynomial 72, [70, 68, 24], ⟨139, true, (190633/500000)⟩⟩, ⟨.polynomial 73, [20, 65, 64], ⟨145, true, (78251/250000)⟩⟩, ⟨.polynomial 74, [30, 14, 63], ⟨469, true, (79701/200000)⟩⟩, ⟨.polynomial 142, [66, 33, 50], ⟨158, true, (48649/100000)⟩⟩, ⟨.polynomial 106, [51, 14, 64], ⟨189, true, (411593/1000000)⟩⟩, ⟨.polynomial 109, [43, 74, 22, 75, 37], ⟨36, true, (79189/500000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (79189/500000)⟩, ⟨189, true, (411593/1000000)⟩, ⟨158, true, (48649/100000)⟩, ⟨469, true, (79701/200000)⟩, ⟨145, true, (78251/250000)⟩, ⟨139, true, (190633/500000)⟩, ⟨138, true, (315977/1000000)⟩, ⟨349, true, (12841/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 79, [54, 6, 77, 15, 42], ⟨358, true, (85389/500000)⟩⟩, ⟨.polynomial 80, [78, 72, 8, 73, 41], ⟨489, true, (3093/15625)⟩⟩, ⟨.polynomial 143, [85, 4, 14, 71, 45], ⟨578, true, (20461/100000)⟩⟩, ⟨.polynomial 83, [47, 72, 16, 50, 44], ⟨17, true, (188367/1000000)⟩⟩, ⟨.polynomial 149, [63, 79, 4, 43, 26], ⟨236, true, (140289/1000000)⟩⟩, ⟨.polynomial 130, [64, 72, 62, 44, 27], ⟨269, true, (23593/100000)⟩⟩, ⟨.polynomial 113, [65, 51, 87, 0, 38], ⟨268, true, (41993/250000)⟩⟩, ⟨.polynomial 150, [7, 56, 65, 82, 29], ⟨356, true, (49449/250000)⟩⟩]
def state79 : List Endpoint := [⟨356, true, (49449/250000)⟩, ⟨268, true, (41993/250000)⟩, ⟨269, true, (23593/100000)⟩, ⟨236, true, (140289/1000000)⟩, ⟨17, true, (188367/1000000)⟩, ⟨578, true, (20461/100000)⟩, ⟨489, true, (3093/15625)⟩, ⟨358, true, (85389/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 121, [92, 53, 89, 11, 40], ⟨468, true, (173867/1000000)⟩⟩, ⟨.polynomial 151, [44, 75, 28, 46, 29], ⟨479, true, (12991/100000)⟩⟩, ⟨.polynomial 144, [49, 76, 18, 77, 56], ⟨279, true, (207919/1000000)⟩⟩, ⟨.polynomial 145, [60, 77, 8, 78, 57], ⟨579, true, (23591/200000)⟩⟩, ⟨.polynomial 146, [94, 57, 69, 13, 75], ⟨169, true, (98629/500000)⟩⟩, ⟨.polynomial 131, [70, 79, 24, 80, 61], ⟨79, true, (236731/1000000)⟩⟩, ⟨.polynomial 147, [1, 80, 15, 81, 62], ⟨179, true, (127571/1000000)⟩⟩, ⟨.polynomial 134, [91, 98, 90, 28, 62, 73, 80], ⟨167, true, (15009/100000)⟩⟩]
def state80 : List Endpoint := [⟨167, true, (15009/100000)⟩, ⟨179, true, (127571/1000000)⟩, ⟨79, true, (236731/1000000)⟩, ⟨169, true, (98629/500000)⟩, ⟨579, true, (23591/200000)⟩, ⟨279, true, (207919/1000000)⟩, ⟨479, true, (12991/100000)⟩, ⟨468, true, (173867/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨167, true, (15009/100000)⟩, ⟨179, true, (127571/1000000)⟩, ⟨79, true, (236731/1000000)⟩, ⟨579, true, (23591/200000)⟩, ⟨279, true, (207919/1000000)⟩, ⟨479, true, (12991/100000)⟩, ⟨468, true, (173867/1000000)⟩, ⟨356, true, (49449/250000)⟩, ⟨268, true, (41993/250000)⟩, ⟨269, true, (23593/100000)⟩, ⟨236, true, (140289/1000000)⟩, ⟨17, true, (188367/1000000)⟩, ⟨489, true, (3093/15625)⟩, ⟨358, true, (85389/500000)⟩, ⟨36, true, (79189/500000)⟩, ⟨469, true, (79701/200000)⟩, ⟨145, true, (78251/250000)⟩, ⟨139, true, (190633/500000)⟩, ⟨245, true, (413603/1000000)⟩, ⟨237, true, (346819/1000000)⟩, ⟨58, true, (319899/500000)⟩, ⟨15, true, (373133/1000000)⟩, ⟨49, true, (151197/250000)⟩, ⟨135, true, (45143/62500)⟩, ⟨178, false, (84489/250000)⟩, ⟨278, false, (139427/250000)⟩, ⟨67, false, (218741/1000000)⟩, ⟨37, true, (26703/62500)⟩, ⟨456, true, (227603/1000000)⟩, ⟨269, false, (5288/15625)⟩, ⟨378, true, (31863/125000)⟩, ⟨69, false, (102517/250000)⟩, ⟨467, true, (45843/250000)⟩, ⟨267, true, (118887/1000000)⟩, ⟨345, false, (142503/500000)⟩, ⟨135, false, (420449/500000)⟩, ⟨134, false, (343853/500000)⟩, ⟨13, true, (370011/1000000)⟩, ⟨689, true, (46017/125000)⟩, ⟨678, false, (51571/200000)⟩, ⟨137, true, (66457/200000)⟩, ⟨24, true, (9797/31250)⟩, ⟨123, true, (285031/1000000)⟩, ⟨345, true, (79551/500000)⟩, ⟨134, true, (276301/500000)⟩, ⟨56, true, (256717/1000000)⟩, ⟨26, true, (7969/62500)⟩, ⟨289, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 25, 26, 28, 29, 30, 31, 33, 36, 38, 39, 42, 43, 44, 48, 50, 55, 56, 57, 58, 60, 61, 62, 63, 66, 68, 70, 72, 74, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 21, [51, 45, 38, 66, 52, 20, 49], ⟨678, true, (93709/500000)⟩⟩, ⟨.polynomial 21, [52, 46, 39, 67, 53, 21, 40], ⟨59, true, (228059/500000)⟩⟩, ⟨.polynomial 88, [45, 13, 18, 29, 46, 68, 37], ⟨47, true, (63947/250000)⟩⟩, ⟨.polynomial 90, [26, 49, 24, 13, 40, 64, 53], ⟨126, true, (208653/1000000)⟩⟩, ⟨.polynomial 152, [59, 50, 2, 66, 26, 65, 33], ⟨45, true, (326571/1000000)⟩⟩, ⟨.polynomial 124, [46, 64, 67, 42, 72, 47, 41], ⟨26, true, (65489/500000)⟩⟩, ⟨.polynomial 91, [1, 65, 34, 43, 73, 29, 42], ⟨56, true, (132149/500000)⟩⟩, ⟨.polynomial 92, [38, 43, 74, 24, 29, 66, 22], ⟨13, false, (477543/1000000)⟩⟩]
def state81 : List Endpoint := [⟨13, false, (477543/1000000)⟩, ⟨56, true, (132149/500000)⟩, ⟨26, true, (65489/500000)⟩, ⟨45, true, (326571/1000000)⟩, ⟨126, true, (208653/1000000)⟩, ⟨47, true, (63947/250000)⟩, ⟨59, true, (228059/500000)⟩, ⟨678, true, (93709/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 92, [75, 25, 23, 45, 30, 67, 44], ⟨69, true, (86939/250000)⟩⟩, ⟨.polynomial 92, [76, 26, 24, 46, 31, 68, 40], ⟨134, true, (291603/500000)⟩⟩, ⟨.polynomial 153, [29, 16, 40, 72, 73, 42, 35], ⟨346, true, (90603/500000)⟩⟩, ⟨.polynomial 95, [67, 51, 24, 65, 71, 64, 35], ⟨345, true, (82013/500000)⟩⟩, ⟨.polynomial 95, [68, 52, 25, 66, 72, 65, 46], ⟨178, true, (389/2000)⟩⟩, ⟨.polynomial 137, [82, 13, 50, 46, 81, 71, 39], ⟨123, true, (60891/200000)⟩⟩, ⟨.polynomial 127, [8, 81, 76], ⟨24, true, (158489/500000)⟩⟩, ⟨.polynomial 98, [29, 82, 4], ⟨34, true, (54073/125000)⟩⟩]
def state82 : List Endpoint := [⟨34, true, (54073/125000)⟩, ⟨24, true, (158489/500000)⟩, ⟨123, true, (60891/200000)⟩, ⟨178, true, (389/2000)⟩, ⟨345, true, (82013/500000)⟩, ⟨346, true, (90603/500000)⟩, ⟨134, true, (291603/500000)⟩, ⟨69, true, (86939/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨34, true, (54073/125000)⟩, ⟨24, true, (158489/500000)⟩, ⟨123, true, (60891/200000)⟩, ⟨178, true, (389/2000)⟩, ⟨345, true, (82013/500000)⟩, ⟨134, true, (291603/500000)⟩, ⟨69, true, (86939/250000)⟩, ⟨13, false, (477543/1000000)⟩, ⟨56, true, (132149/500000)⟩, ⟨26, true, (65489/500000)⟩, ⟨126, true, (208653/1000000)⟩, ⟨47, true, (63947/250000)⟩, ⟨678, true, (93709/500000)⟩, ⟨167, true, (15009/100000)⟩, ⟨179, true, (127571/1000000)⟩, ⟨79, true, (236731/1000000)⟩, ⟨579, true, (23591/200000)⟩, ⟨279, true, (207919/1000000)⟩, ⟨479, true, (12991/100000)⟩, ⟨356, true, (49449/250000)⟩, ⟨268, true, (41993/250000)⟩, ⟨269, true, (23593/100000)⟩, ⟨17, true, (188367/1000000)⟩, ⟨489, true, (3093/15625)⟩, ⟨36, true, (79189/500000)⟩, ⟨145, true, (78251/250000)⟩, ⟨245, true, (413603/1000000)⟩, ⟨135, true, (45143/62500)⟩, ⟨67, false, (218741/1000000)⟩, ⟨456, true, (227603/1000000)⟩, ⟨467, true, (45843/250000)⟩, ⟨267, true, (118887/1000000)⟩, ⟨689, true, (46017/125000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨89, false, (217801/250000)⟩, ⟨59, false, (78442554757/125000000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 32, 34, 39, 42, 44, 48, 49, 54, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 154, [24, 8, 19], ⟨35, true, (77559/125000)⟩⟩, ⟨.polynomial 35, [51, 23, 40], ⟨15, true, (374367/1000000)⟩⟩, ⟨.polynomial 148, [10, 52, 30], ⟨567, true, (138557/1000000)⟩⟩, ⟨.polynomial 117, [51, 9, 35], ⟨89, true, (202223/250000)⟩⟩, ⟨.polynomial 117, [52, 10, 38], ⟨689, false, (26903/62500)⟩⟩, ⟨.polynomial 43, [36, 25, 17], ⟨278, true, (474277/1000000)⟩⟩, ⟨.polynomial 46, [51, 50, 19], ⟨137, true, (33609/100000)⟩⟩, ⟨.polynomial 50, [37, 25, 45], ⟨469, true, (203141/500000)⟩⟩]
def state83 : List Endpoint := [⟨469, true, (203141/500000)⟩, ⟨137, true, (33609/100000)⟩, ⟨278, true, (474277/1000000)⟩, ⟨689, false, (26903/62500)⟩, ⟨89, true, (202223/250000)⟩, ⟨567, true, (138557/1000000)⟩, ⟨15, true, (374367/1000000)⟩, ⟨35, true, (77559/125000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 51, [11, 22, 45], ⟨189, true, (415071/1000000)⟩⟩, ⟨.polynomial 52, [47, 4, 46], ⟨678, false, (7639/31250)⟩⟩, ⟨.polynomial 52, [22, 48, 47], ⟨689, true, (186709/500000)⟩⟩, ⟨.polynomial 56, [9], ⟨13, true, (374367/1000000)⟩⟩, ⟨.polynomial 56, [19], ⟨15, false, (477543/1000000)⟩⟩, ⟨.polynomial 57, [38], ⟨134, false, (171749/250000)⟩⟩, ⟨.polynomial 57, [19], ⟨145, false, (208397/500000)⟩⟩, ⟨.polynomial 58, [19], ⟨135, false, (417987/500000)⟩⟩]
def state84 : List Endpoint := [⟨135, false, (417987/500000)⟩, ⟨145, false, (208397/500000)⟩, ⟨134, false, (171749/250000)⟩, ⟨15, false, (477543/1000000)⟩, ⟨13, true, (374367/1000000)⟩, ⟨689, true, (186709/500000)⟩, ⟨678, false, (7639/31250)⟩, ⟨189, true, (415071/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [3, 55, 38, 66, 25, 62, 26], ⟨267, true, (122919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [4, 56, 39, 67, 16, 44], ⟨357, true, (130749/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [5, 57, 40, 68, 6, 2], ⟨137, false, (437461/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [54, 35, 34, 69, 70, 48, 11], ⟨467, true, (47551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [54, 9, 26, 68, 54], ⟨69, false, (202393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, true⟩, [55, 10, 27, 69, 70, 12], ⟨169, true, (25693/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [55, 11, 43, 42, 55], ⟨269, false, (321753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [56, 60, 40, 17, 49, 65, 64], ⟨457, true, (127543/1000000)⟩⟩]
def state85 : List Endpoint := [⟨457, true, (127543/1000000)⟩, ⟨269, false, (321753/1000000)⟩, ⟨169, true, (25693/125000)⟩, ⟨69, false, (202393/500000)⟩, ⟨467, true, (47551/250000)⟩, ⟨137, false, (437461/1000000)⟩, ⟨357, true, (130749/500000)⟩, ⟨267, true, (122919/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨457, true, (127543/1000000)⟩, ⟨269, false, (321753/1000000)⟩, ⟨169, true, (25693/125000)⟩, ⟨69, false, (202393/500000)⟩, ⟨467, true, (47551/250000)⟩, ⟨137, false, (437461/1000000)⟩, ⟨357, true, (130749/500000)⟩, ⟨267, true, (122919/1000000)⟩, ⟨135, false, (417987/500000)⟩, ⟨145, false, (208397/500000)⟩, ⟨134, false, (171749/250000)⟩, ⟨13, true, (374367/1000000)⟩, ⟨689, true, (186709/500000)⟩, ⟨678, false, (7639/31250)⟩, ⟨469, true, (203141/500000)⟩, ⟨137, true, (33609/100000)⟩, ⟨689, false, (26903/62500)⟩, ⟨89, true, (202223/250000)⟩, ⟨567, true, (138557/1000000)⟩, ⟨15, true, (374367/1000000)⟩, ⟨35, true, (77559/125000)⟩, ⟨34, true, (54073/125000)⟩, ⟨24, true, (158489/500000)⟩, ⟨123, true, (60891/200000)⟩, ⟨69, true, (86939/250000)⟩, ⟨26, true, (65489/500000)⟩, ⟨47, true, (63947/250000)⟩, ⟨678, true, (93709/500000)⟩, ⟨268, true, (41993/250000)⟩, ⟨489, true, (3093/15625)⟩, ⟨289, false, (863143/1000000)⟩, ⟨35, false, (857171/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 35, 36, 44, 47, 57, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [8, 34, 15, 6, 11, 19], ⟨17, true, (38431/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [10, 35, 36, 1, 22, 21, 12], ⟨37, true, (44227/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [18, 34, 35, 29, 43, 5], ⟨67, false, (104891/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [19, 35, 36, 30, 27, 20], ⟨79, true, (124949/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,9, false⟩, [20, 36, 37, 31, 18, 33], ⟨479, true, (130547/1000000)⟩⟩, ⟨.polynomial 62, [42, 23], ⟨135, true, (738407/1000000)⟩⟩, ⟨.polynomial 104, [32, 2, 1], ⟨49, true, (636233/1000000)⟩⟩, ⟨.polynomial 66, [49, 6, 41], ⟨15, true, (75631/200000)⟩⟩]
def state86 : List Endpoint := [⟨15, true, (75631/200000)⟩, ⟨49, true, (636233/1000000)⟩, ⟨135, true, (738407/1000000)⟩, ⟨479, true, (130547/1000000)⟩, ⟨79, true, (124949/500000)⟩, ⟨67, false, (104891/500000)⟩, ⟨37, true, (44227/100000)⟩, ⟨17, true, (38431/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 141, [15, 36, 35], ⟨278, true, (478309/1000000)⟩⟩, ⟨.polynomial 72, [47, 45, 11], ⟨139, true, (48943/125000)⟩⟩, ⟨.polynomial 74, [14, 5, 43], ⟨469, true, (413751/1000000)⟩⟩, ⟨.polynomial 109, [22, 48, 9, 49, 16], ⟨36, true, (173609/1000000)⟩⟩, ⟨.polynomial 83, [23, 46, 4, 27, 20], ⟨17, true, (96839/500000)⟩⟩, ⟨.polynomial 149, [38, 50, 1, 20, 10], ⟨236, true, (39947/250000)⟩⟩, ⟨.polynomial 130, [39, 47, 38, 21, 11], ⟨269, true, (261827/1000000)⟩⟩, ⟨.polynomial 113, [40, 27, 56, 0, 18], ⟨268, true, (180983/1000000)⟩⟩]
def state87 : List Endpoint := [⟨268, true, (180983/1000000)⟩, ⟨269, true, (261827/1000000)⟩, ⟨236, true, (39947/250000)⟩, ⟨17, true, (96839/500000)⟩, ⟨36, true, (173609/1000000)⟩, ⟨469, true, (413751/1000000)⟩, ⟨139, true, (48943/125000)⟩, ⟨278, true, (478309/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 155, [23, 28, 0, 49, 17], ⟨678, true, (24371/125000)⟩⟩, ⟨.polynomial 144, [24, 49, 8, 50, 30], ⟨279, true, (3574/15625)⟩⟩, ⟨.polynomial 90, [12, 43, 10, 4, 29, 57, 49], ⟨126, true, (223941/1000000)⟩⟩, ⟨.polynomial 124, [41, 57, 59, 30, 62, 42, 29], ⟨26, true, (134803/1000000)⟩⟩, ⟨.polynomial 92, [23, 30, 63, 10, 13, 58, 9], ⟨13, false, (88219/200000)⟩⟩, ⟨.polynomial 43, [28, 5, 4], ⟨278, true, (49887/100000)⟩⟩, ⟨.polynomial 44, [4, 52, 54], ⟨278, false, (541407/1000000)⟩⟩, ⟨.polynomial 44, [1, 5, 55], ⟨289, true, (410303/500000)⟩⟩]
def state88 : List Endpoint := [⟨289, true, (410303/500000)⟩, ⟨278, false, (541407/1000000)⟩, ⟨278, true, (49887/100000)⟩, ⟨13, false, (88219/200000)⟩, ⟨26, true, (134803/1000000)⟩, ⟨126, true, (223941/1000000)⟩, ⟨279, true, (3574/15625)⟩, ⟨678, true, (24371/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨289, true, (410303/500000)⟩, ⟨278, false, (541407/1000000)⟩, ⟨13, false, (88219/200000)⟩, ⟨26, true, (134803/1000000)⟩, ⟨126, true, (223941/1000000)⟩, ⟨279, true, (3574/15625)⟩, ⟨678, true, (24371/125000)⟩, ⟨268, true, (180983/1000000)⟩, ⟨17, true, (96839/500000)⟩, ⟨289, false, (863143/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 3, 4, 5, 6, 7, 8, 11, 54, 56, 57, 58, 63, 66] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 52, [6, 11, 10], ⟨689, true, (47621/125000)⟩⟩, ⟨.polynomial 56, [3], ⟨15, false, (88219/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [0, 14, 10, 16, 5, 15, 6], ⟨267, true, (129421/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [4, 9, 10, 0, 8, 3], ⟨269, true, (17039/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [13, 3, 0, 11, 13], ⟨269, false, (37649/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [14, 4, 1, 12, 14], ⟨689, false, (6399/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, true⟩, [0, 16, 17, 12, 13, 1], ⟨267, false, (123301/1000000)⟩⟩]
def state89 : List Endpoint := [⟨267, false, (123301/1000000)⟩, ⟨689, false, (6399/15625)⟩, ⟨269, false, (37649/125000)⟩, ⟨269, true, (17039/62500)⟩, ⟨267, true, (129421/1000000)⟩, ⟨15, false, (88219/200000)⟩, ⟨689, true, (47621/125000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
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
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 4) (u := 0) (low := (129421/1000000)) (high := (123301/1000000))
    hstate89 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmmpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpp
