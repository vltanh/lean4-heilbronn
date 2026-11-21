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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-37845541379/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12198507764169/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2022078243/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7696557/315005000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((33790046287/502000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-47142274751/1255000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3157832940771/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1615945759397/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10380485843493/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((172160817401463/251000000000000))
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

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨469, false, (20928365349/31500500000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨125, false, (523395203/630010000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (1707836592523/2510000000000)⟩, ⟨24, false, (1696685582523/2510000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (19645048192033/125500000000000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (83871665636757/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52145641123/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52145641123/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20928365349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (8263715337/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((8263715337/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141355773/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141355773/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (172160817401463/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((172160817401463/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52767327461/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52767327461/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (523395203/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((523395203/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10574340359/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10574340359/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1707836592523/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1707836592523/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1696685582523/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1696685582523/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (19645048192033/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-19645048192033/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109644227/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109644227/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (83871665636757/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-83871665636757/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 45, 36], ⟨349, true, (171267/500000)⟩⟩, ⟨.polynomial 1, [84, 74, 81, 79, 29], ⟨13, true, (11053/100000)⟩⟩, ⟨.polynomial 2, [84, 62, 82, 66, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [68, 64, 67, 65, 19], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [87, 58, 2, 73, 30], ⟨123, true, (108819/1000000)⟩⟩, ⟨.polynomial 5, [63, 55, 60, 59, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [63, 52, 5, 58, 12], ⟨346, true, (13209/125000)⟩⟩, ⟨.polynomial 7, [61, 53, 60, 59, 13], ⟨356, true, (131927/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (131927/1000000)⟩, ⟨346, true, (13209/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (108819/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (11053/100000)⟩, ⟨349, true, (171267/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 50, 63, 52, 18], ⟨148, true, (141543/1000000)⟩⟩, ⟨.polynomial 9, [87, 53, 82, 67, 17], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 10, [88, 45, 82, 64, 32], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 11, [91, 65, 84, 6, 24], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 12, [9, 51, 83, 76, 35], ⟨129, true, (111229/1000000)⟩⟩, ⟨.polynomial 13, [77, 43, 9, 49, 15], ⟨279, true, (115503/1000000)⟩⟩, ⟨.polynomial 14, [66, 75, 60, 77, 63, 76, 32], ⟨169, true, (110187/1000000)⟩⟩, ⟨.polynomial 15, [69, 94, 88, 83, 3, 77, 41], ⟨126, true, (721/6250)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (721/6250)⟩, ⟨169, true, (110187/1000000)⟩, ⟨279, true, (115503/1000000)⟩, ⟨129, true, (111229/1000000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (141543/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 61, 51, 92, 88, 65, 23], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 17, [83, 63, 79, 16, 82, 70, 34], ⟨456, true, (111223/1000000)⟩⟩, ⟨.polynomial 18, [99, 57, 91, 82, 98, 59, 31], ⟨49, true, (301801/1000000)⟩⟩, ⟨.polynomial 19, [101, 53, 0, 81, 16, 1, 33], ⟨56, true, (33483/250000)⟩⟩, ⟨.polynomial 20, [102, 53, 84, 92, 17, 63, 43], ⟨257, true, (23853/200000)⟩⟩, ⟨.polynomial 21, [79, 53, 65, 68, 75, 59, 30], ⟨568, true, (14543/125000)⟩⟩, ⟨.polynomial 22, [100, 53, 95, 67, 10, 55, 30], ⟨79, true, (24481/250000)⟩⟩, ⟨.polynomial 23, [100, 98, 16], ⟨34, true, (36459/125000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (36459/125000)⟩, ⟨79, true, (24481/250000)⟩, ⟨568, true, (14543/125000)⟩, ⟨257, true, (23853/200000)⟩, ⟨56, true, (33483/250000)⟩, ⟨49, true, (301801/1000000)⟩, ⟨456, true, (111223/1000000)⟩, ⟨17, true, (6461/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 7, 59], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 25, [5, 95, 3], ⟨58, true, (85819/250000)⟩⟩, ⟨.polynomial 26, [98, 3, 59], ⟨59, true, (70981/250000)⟩⟩, ⟨.polynomial 27, [95, 89, 19], ⟨235, true, (317927/1000000)⟩⟩, ⟨.polynomial 28, [93, 90, 10], ⟨245, true, (297223/1000000)⟩⟩, ⟨.polynomial 29, [8, 15, 62], ⟨259, true, (40971/125000)⟩⟩, ⟨.polynomial 30, [38, 22, 82], ⟨156, false, (40723/62500)⟩⟩, ⟨.polynomial 31, [20, 76, 64], ⟨359, true, (358429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (358429/1000000)⟩, ⟨156, false, (40723/62500)⟩, ⟨259, true, (40971/125000)⟩, ⟨245, true, (297223/1000000)⟩, ⟨235, true, (317927/1000000)⟩, ⟨59, true, (70981/250000)⟩, ⟨58, true, (85819/250000)⟩, ⟨15, true, (9043/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 78, 17], ⟨139, true, (296187/1000000)⟩⟩, ⟨.polynomial 33, [107, 62], ⟨248, true, (23661/250000)⟩⟩, ⟨.polynomial 34, [9, 3], ⟨16, true, (52533/500000)⟩⟩, ⟨.polynomial 35, [8, 35], ⟨69, true, (24037/200000)⟩⟩, ⟨.polynomial 36, [73, 39], ⟨146, true, (3369/25000)⟩⟩, ⟨.polynomial 37, [5, 42], ⟨589, true, (116673/1000000)⟩⟩, ⟨.polynomial 38, [13], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 39, [83], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨589, true, (116673/1000000)⟩, ⟨146, true, (3369/25000)⟩, ⟨69, true, (24037/200000)⟩, ⟨16, true, (52533/500000)⟩, ⟨248, true, (23661/250000)⟩, ⟨139, true, (296187/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨589, true, (116673/1000000)⟩, ⟨146, true, (3369/25000)⟩, ⟨69, true, (24037/200000)⟩, ⟨16, true, (52533/500000)⟩, ⟨248, true, (23661/250000)⟩, ⟨139, true, (296187/1000000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨259, true, (40971/125000)⟩, ⟨245, true, (297223/1000000)⟩, ⟨235, true, (317927/1000000)⟩, ⟨58, true, (85819/250000)⟩, ⟨15, true, (9043/31250)⟩, ⟨34, true, (36459/125000)⟩, ⟨79, true, (24481/250000)⟩, ⟨257, true, (23853/200000)⟩, ⟨56, true, (33483/250000)⟩, ⟨17, true, (6461/62500)⟩, ⟨126, true, (721/6250)⟩, ⟨129, true, (111229/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (141543/1000000)⟩, ⟨356, true, (131927/1000000)⟩, ⟨346, true, (13209/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 24, 27, 29, 30, 31, 32, 33, 34, 41, 43, 44, 46, 47, 48, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 97, 98, 99, 102, 104, 105, 107, 110, 111, 112, 114, 115, 117, 118, 120, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [66], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 26, 80, 81, 78, 22, 59], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 27, 81, 82, 20, 66, 57], ⟨167, true, (5763/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [50, 28, 82, 83, 79, 10, 57], ⟨169, true, (136801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 28, 21, 84, 82, 71, 61], ⟨468, true, (30249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [49, 66, 9, 85, 17, 31, 7], ⟨568, true, (139139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [48, 58, 24, 83, 52, 51], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [49, 59, 25, 84, 48, 46], ⟨78, false, (735583/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (139139/1000000)⟩, ⟨468, true, (30249/250000)⟩, ⟨169, true, (136801/1000000)⟩, ⟨167, true, (5763/50000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 60, 26, 85, 22, 77, 76], ⟨347, true, (191353/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 61, 27, 86, 87, 66, 32], ⟨478, true, (126049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 4, 85, 27, 95, 21, 84], ⟨236, true, (23373/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 62, 26, 88, 95, 21, 83], ⟨247, true, (340181/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 62, 87, 17, 34, 71, 69], ⟨456, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [50, 0, 84, 86, 85, 22], ⟨269, true, (34429/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [51, 1, 85, 87, 49, 70], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 18, 34, 88, 89, 82, 78], ⟨368, true, (22547/200000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34429/250000)⟩, ⟨456, true, (26033/200000)⟩, ⟨247, true, (340181/1000000)⟩, ⟨236, true, (23373/200000)⟩, ⟨478, true, (126049/1000000)⟩, ⟨347, true, (191353/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [50, 66, 86, 35, 26, 75, 73], ⟨456, true, (17041/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 67, 87, 36, 5, 72, 7], ⟨467, true, (62499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 21, 83, 43, 103, 102, 100], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 70, 79, 40, 20, 32, 95], ⟨17, true, (141507/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 16, 81, 85, 86, 28], ⟨356, true, (142697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 73, 76, 79, 105, 104, 103], ⟨27, true, (34259/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 74, 77, 80, 36, 103, 23], ⟨37, true, (82359/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [8, 71, 76, 5, 95, 9], ⟨279, true, (123229/1000000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (123229/1000000)⟩, ⟨37, true, (82359/250000)⟩, ⟨27, true, (34259/250000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨467, true, (62499/500000)⟩, ⟨456, true, (17041/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨279, true, (123229/1000000)⟩, ⟨37, true, (82359/250000)⟩, ⟨27, true, (34259/250000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨467, true, (62499/500000)⟩, ⟨456, true, (17041/125000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34429/250000)⟩, ⟨236, true, (23373/200000)⟩, ⟨347, true, (191353/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (30249/250000)⟩, ⟨169, true, (136801/1000000)⟩, ⟨167, true, (5763/50000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨248, true, (23661/250000)⟩, ⟨257, true, (23853/200000)⟩, ⟨129, true, (111229/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 40, 44, 45, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [5, 70, 65], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 42, [71, 68, 16], ⟨48, true, (76749/250000)⟩⟩, ⟨.polynomial 43, [71, 6, 49], ⟨15, true, (327507/1000000)⟩⟩, ⟨.polynomial 44, [14, 66, 6], ⟨235, true, (176281/500000)⟩⟩, ⟨.polynomial 45, [15, 14, 60], ⟨239, true, (347581/1000000)⟩⟩, ⟨.polynomial 46, [70, 68, 12], ⟨245, true, (40291/125000)⟩⟩, ⟨.polynomial 47, [29, 6, 52], ⟨259, true, (167747/500000)⟩⟩, ⟨.polynomial 0, [19, 62, 55], ⟨349, true, (377353/1000000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (377353/1000000)⟩, ⟨259, true, (167747/500000)⟩, ⟨245, true, (40291/125000)⟩, ⟨239, true, (347581/1000000)⟩, ⟨235, true, (176281/500000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨48, true, (76749/250000)⟩, ⟨24, true, (302991/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [66, 65, 25], ⟨137, true, (15063/50000)⟩⟩, ⟨.polynomial 49, [67, 17, 54], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 50, [68, 66, 26], ⟨139, true, (322801/1000000)⟩⟩, ⟨.polynomial 51, [17, 59, 54], ⟨469, true, (155499/500000)⟩⟩, ⟨.polynomial 52, [30, 58, 55], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 2, [12, 37, 85, 77, 46], ⟨29, true, (56043/500000)⟩⟩, ⟨.polynomial 53, [80, 78, 9, 36, 45], ⟨234, true, (1737/15625)⟩⟩, ⟨.polynomial 3, [80, 8, 79, 78, 49], ⟨269, true, (138757/1000000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (138757/1000000)⟩, ⟨234, true, (1737/15625)⟩, ⟨29, true, (56043/500000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨469, true, (155499/500000)⟩, ⟨139, true, (322801/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (15063/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [87, 74, 37, 19, 46], ⟨36, true, (6457/62500)⟩⟩, ⟨.polynomial 5, [79, 7, 77, 76, 37], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 55, [3, 70, 12, 78, 37], ⟨248, true, (32937/250000)⟩⟩, ⟨.polynomial 8, [80, 71, 79, 73, 38], ⟨148, true, (54389/250000)⟩⟩, ⟨.polynomial 56, [80, 71, 12, 72, 39], ⟨489, true, (2859/20000)⟩⟩, ⟨.polynomial 9, [92, 75, 18, 83, 51], ⟨45, true, (859/4000)⟩⟩, ⟨.polynomial 57, [81, 74, 4, 76, 48], ⟨345, true, (125401/1000000)⟩⟩, ⟨.polynomial 58, [44, 70, 20, 14, 53], ⟨17, true, (143271/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (143271/1000000)⟩, ⟨345, true, (125401/1000000)⟩, ⟨45, true, (859/4000)⟩, ⟨489, true, (2859/20000)⟩, ⟨148, true, (54389/250000)⟩, ⟨248, true, (32937/250000)⟩, ⟨358, true, (14069/100000)⟩, ⟨36, true, (6457/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [10, 73, 92, 88, 63], ⟨129, true, (11417/100000)⟩⟩, ⟨.polynomial 13, [89, 68, 9, 73, 34], ⟨279, true, (123383/1000000)⟩⟩, ⟨.polynomial 15, [85, 31, 23, 37, 47, 89, 67], ⟨126, true, (167003/1000000)⟩⟩, ⟨.polynomial 59, [79, 38, 9, 92, 87, 90, 46], ⟨268, true, (106541/1000000)⟩⟩, ⟨.polynomial 60, [6, 86, 35, 49, 98, 87, 48], ⟨56, true, (171933/1000000)⟩⟩, ⟨.polynomial 61, [10, 85, 8, 40, 93, 37, 60], ⟨346, true, (122301/1000000)⟩⟩, ⟨.polynomial 62, [89, 100, 27, 0, 51, 37, 71], ⟨146, true, (164343/1000000)⟩⟩, ⟨.polynomial 20, [30, 77, 95, 100, 17, 84, 70], ⟨257, true, (15363/125000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (15363/125000)⟩, ⟨146, true, (164343/1000000)⟩, ⟨346, true, (122301/1000000)⟩, ⟨56, true, (171933/1000000)⟩, ⟨268, true, (106541/1000000)⟩, ⟨126, true, (167003/1000000)⟩, ⟨279, true, (123383/1000000)⟩, ⟨129, true, (11417/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [9, 77, 86, 40, 91, 47, 52], ⟨568, true, (22033/125000)⟩⟩, ⟨.polynomial 63, [13, 89, 23, 21, 93, 49, 53], ⟨689, true, (43641/250000)⟩⟩, ⟨.polynomial 22, [105, 78, 31, 89, 55, 80, 64], ⟨79, true, (60827/500000)⟩⟩, ⟨.polynomial 23, [18, 105, 5], ⟨34, true, (318613/1000000)⟩⟩, ⟨.polynomial 24, [105, 12, 83], ⟨15, true, (329271/1000000)⟩⟩, ⟨.polynomial 29, [5, 11, 83], ⟨259, true, (339287/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (329271/1000000)⟩⟩, ⟨.polynomial 40, [16], ⟨135, false, (874599/1000000)⟩⟩]
def state12 : List Endpoint := [⟨135, false, (874599/1000000)⟩, ⟨13, true, (329271/1000000)⟩, ⟨259, true, (339287/1000000)⟩, ⟨15, true, (329271/1000000)⟩, ⟨34, true, (318613/1000000)⟩, ⟨79, true, (60827/500000)⟩, ⟨689, true, (43641/250000)⟩, ⟨568, true, (22033/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [82, 10, 110, 23, 3, 99, 94], ⟨156, true, (166573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 11, 111, 24, 17, 32, 91], ⟨167, true, (123879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [84, 12, 112, 25, 110, 31, 91], ⟨169, true, (142117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 46, 14, 26, 41, 103, 95], ⟨468, true, (127839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 91, 20, 113, 49, 107, 17], ⟨267, true, (13351/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 92, 21, 114, 9, 22, 106], ⟨347, true, (19651/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 93, 22, 115, 44, 98, 26], ⟨478, true, (28141/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 14, 114, 18, 120, 43, 113], ⟨236, true, (6027/50000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (6027/50000)⟩, ⟨478, true, (28141/200000)⟩, ⟨347, true, (19651/100000)⟩, ⟨267, true, (13351/125000)⟩, ⟨468, true, (127839/1000000)⟩, ⟨169, true, (142117/1000000)⟩, ⟨167, true, (123879/1000000)⟩, ⟨156, true, (166573/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (6027/50000)⟩, ⟨478, true, (28141/200000)⟩, ⟨347, true, (19651/100000)⟩, ⟨267, true, (13351/125000)⟩, ⟨468, true, (127839/1000000)⟩, ⟨169, true, (142117/1000000)⟩, ⟨167, true, (123879/1000000)⟩, ⟨156, true, (166573/500000)⟩, ⟨135, false, (874599/1000000)⟩, ⟨13, true, (329271/1000000)⟩, ⟨259, true, (339287/1000000)⟩, ⟨15, true, (329271/1000000)⟩, ⟨34, true, (318613/1000000)⟩, ⟨79, true, (60827/500000)⟩, ⟨689, true, (43641/250000)⟩, ⟨146, true, (164343/1000000)⟩, ⟨346, true, (122301/1000000)⟩, ⟨268, true, (106541/1000000)⟩, ⟨126, true, (167003/1000000)⟩, ⟨129, true, (11417/100000)⟩, ⟨345, true, (125401/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨248, true, (32937/250000)⟩, ⟨29, true, (56043/500000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (15063/50000)⟩, ⟨245, true, (40291/125000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨37, true, (82359/250000)⟩, ⟨27, true, (34259/250000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨456, true, (17041/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 25, 28, 29, 34, 35, 38, 39, 42, 47, 49, 50, 51, 55, 57, 61, 62, 67, 68, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 57, 13, 79, 28, 27, 74], ⟨247, true, (90413/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 32, 74, 1, 31, 30, 80], ⟨67, true, (65273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 34, 75, 77, 76, 12], ⟨269, true, (139269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 18, 21, 78, 79, 74, 28], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [48, 60, 21, 22, 31, 69, 67], ⟨456, true, (142123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [49, 61, 22, 23, 4, 66, 6], ⟨467, true, (66171/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 21, 75, 22, 89, 34, 88], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 14, 76, 38, 88, 16], ⟨36, true, (22009/200000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (22009/200000)⟩, ⟨26, true, (60043/500000)⟩, ⟨467, true, (66171/500000)⟩, ⟨456, true, (142123/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (139269/1000000)⟩, ⟨67, true, (65273/500000)⟩, ⟨247, true, (90413/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 66, 34, 46, 44, 45], ⟨347, false, (100277/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 66, 75, 47, 18, 20, 87], ⟨17, true, (75681/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 68, 71, 74, 22, 91, 19], ⟨37, true, (177613/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 66, 70, 72, 15, 67, 25], ⟨678, true, (28367/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [45, 66, 71, 6, 40, 5, 35], ⟨27, true, (35389/250000)⟩⟩, ⟨.polynomial 64, [41, 59], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 41, [7, 94, 89], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 42, [95, 92, 19], ⟨48, true, (313839/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (313839/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨27, true, (35389/250000)⟩, ⟨678, true, (28367/250000)⟩, ⟨37, true, (177613/500000)⟩, ⟨17, true, (75681/500000)⟩, ⟨347, false, (100277/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [95, 6, 74], ⟨15, true, (168681/500000)⟩⟩, ⟨.polynomial 65, [17, 20, 85], ⟨237, true, (80087/250000)⟩⟩, ⟨.polynomial 45, [18, 15, 85], ⟨239, true, (352809/1000000)⟩⟩, ⟨.polynomial 46, [94, 92, 14], ⟨245, true, (328123/1000000)⟩⟩, ⟨.polynomial 0, [22, 86, 79], ⟨349, true, (38251/100000)⟩⟩, ⟨.polynomial 48, [90, 89, 27], ⟨137, true, (309879/1000000)⟩⟩, ⟨.polynomial 49, [91, 18, 78], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 50, [92, 90, 28], ⟨139, true, (328117/1000000)⟩⟩]
def state16 : List Endpoint := [⟨139, true, (328117/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (309879/1000000)⟩, ⟨349, true, (38251/100000)⟩, ⟨245, true, (328123/1000000)⟩, ⟨239, true, (352809/1000000)⟩, ⟨237, true, (80087/250000)⟩, ⟨15, true, (168681/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [18, 83, 78], ⟨469, true, (159171/500000)⟩⟩, ⟨.polynomial 2, [10, 44, 107, 99, 70], ⟨29, true, (56753/500000)⟩⟩, ⟨.polynomial 53, [102, 100, 7, 48, 69], ⟨234, true, (31667/250000)⟩⟩, ⟨.polynomial 5, [47, 4, 98, 97, 64], ⟨358, true, (141839/1000000)⟩⟩, ⟨.polynomial 55, [1, 91, 8, 99, 64], ⟨248, true, (6911/50000)⟩⟩, ⟨.polynomial 56, [100, 91, 8, 92, 65], ⟨489, true, (144517/1000000)⟩⟩, ⟨.polynomial 9, [111, 95, 13, 50, 38], ⟨45, true, (108669/500000)⟩⟩, ⟨.polynomial 57, [101, 94, 3, 96, 70], ⟨345, true, (125789/1000000)⟩⟩]
def state17 : List Endpoint := [⟨345, true, (125789/1000000)⟩, ⟨45, true, (108669/500000)⟩, ⟨489, true, (144517/1000000)⟩, ⟨248, true, (6911/50000)⟩, ⟨358, true, (141839/1000000)⟩, ⟨234, true, (31667/250000)⟩, ⟨29, true, (56753/500000)⟩, ⟨469, true, (159171/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨345, true, (125789/1000000)⟩, ⟨45, true, (108669/500000)⟩, ⟨489, true, (144517/1000000)⟩, ⟨248, true, (6911/50000)⟩, ⟨358, true, (141839/1000000)⟩, ⟨29, true, (56753/500000)⟩, ⟨469, true, (159171/500000)⟩, ⟨139, true, (328117/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (309879/1000000)⟩, ⟨245, true, (328123/1000000)⟩, ⟨237, true, (80087/250000)⟩, ⟨15, true, (168681/500000)⟩, ⟨48, true, (313839/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨27, true, (35389/250000)⟩, ⟨678, true, (28367/250000)⟩, ⟨37, true, (177613/500000)⟩, ⟨347, false, (100277/200000)⟩, ⟨36, true, (22009/200000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (142123/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨67, true, (65273/500000)⟩, ⟨247, true, (90413/250000)⟩, ⟨236, true, (6027/50000)⟩, ⟨169, true, (142117/1000000)⟩, ⟨135, false, (874599/1000000)⟩, ⟨13, true, (329271/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 31, 32, 37, 40, 41, 53, 56, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 58, [29, 56, 12, 9, 28], ⟨17, true, (154543/1000000)⟩⟩, ⟨.polynomial 66, [12, 58, 26, 65, 20], ⟨279, true, (126501/1000000)⟩⟩, ⟨.polynomial 12, [7, 60, 78, 74, 50], ⟨129, true, (57321/500000)⟩⟩, ⟨.polynomial 15, [71, 24, 15, 29, 32, 74, 53], ⟨126, true, (35283/200000)⟩⟩, ⟨.polynomial 59, [65, 30, 8, 77, 73, 75, 39], ⟨268, true, (108007/1000000)⟩⟩, ⟨.polynomial 60, [6, 72, 27, 34, 83, 73, 41], ⟨56, true, (22807/125000)⟩⟩, ⟨.polynomial 61, [9, 71, 8, 32, 78, 29, 47], ⟨346, true, (125461/1000000)⟩⟩, ⟨.polynomial 67, [36, 13, 14, 85, 83, 0, 56], ⟨146, true, (176877/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (176877/1000000)⟩, ⟨346, true, (125461/1000000)⟩, ⟨56, true, (22807/125000)⟩, ⟨268, true, (108007/1000000)⟩, ⟨126, true, (35283/200000)⟩, ⟨129, true, (57321/500000)⟩, ⟨279, true, (126501/1000000)⟩, ⟨17, true, (154543/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [22, 63, 80, 85, 13, 70, 56], ⟨257, true, (24681/200000)⟩⟩, ⟨.polynomial 63, [39, 74, 17, 15, 78, 36, 45], ⟨689, true, (179217/1000000)⟩⟩, ⟨.polynomial 22, [89, 63, 22, 74, 39, 65, 38], ⟨79, true, (15901/125000)⟩⟩, ⟨.polynomial 23, [31, 89, 4], ⟨34, true, (164253/500000)⟩⟩, ⟨.polynomial 24, [89, 11, 68], ⟨15, true, (340543/1000000)⟩⟩, ⟨.polynomial 29, [4, 11, 68], ⟨259, true, (171453/500000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (340543/1000000)⟩⟩, ⟨.polynomial 40, [15], ⟨135, false, (874211/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (874211/1000000)⟩, ⟨13, true, (340543/1000000)⟩, ⟨259, true, (171453/500000)⟩, ⟨15, true, (340543/1000000)⟩, ⟨34, true, (164253/500000)⟩, ⟨79, true, (15901/125000)⟩, ⟨689, true, (179217/1000000)⟩, ⟨257, true, (24681/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [67, 9, 94, 36, 15, 25, 75], ⟨167, true, (3961/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [68, 10, 95, 37, 93, 24, 75], ⟨169, true, (144231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 50, 12, 38, 31, 87, 79], ⟨468, true, (128953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 75, 18, 96, 40, 90, 15], ⟨267, true, (10857/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 76, 19, 97, 8, 20, 90], ⟨347, true, (198183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 77, 20, 98, 6, 5], ⟨137, false, (579853/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 78, 21, 99, 35, 83, 52], ⟨478, true, (14167/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 78, 12, 100, 37, 33, 95], ⟨247, true, (182497/500000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (182497/500000)⟩, ⟨478, true, (14167/100000)⟩, ⟨137, false, (579853/1000000)⟩, ⟨347, true, (198183/1000000)⟩, ⟨267, true, (10857/100000)⟩, ⟨468, true, (128953/1000000)⟩, ⟨169, true, (144231/1000000)⟩, ⟨167, true, (3961/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [70, 79, 13, 101, 102, 46, 30], ⟨467, true, (134221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 42, 100, 49, 106, 36, 99], ⟨236, true, (121743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 58, 97, 0, 42, 44, 103], ⟨67, true, (33647/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 49, 98, 100, 99, 13], ⟨269, true, (34939/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 20, 24, 101, 102, 97, 36], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [71, 83, 24, 25, 39, 92, 90], ⟨456, true, (35773/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 22, 97, 23, 111, 44, 110], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 87, 40, 68, 16, 18], ⟨17, true, (78469/500000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (78469/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (35773/250000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨269, true, (34939/250000)⟩, ⟨67, true, (33647/250000)⟩, ⟨236, true, (121743/1000000)⟩, ⟨467, true, (134221/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (78469/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (35773/250000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨269, true, (34939/250000)⟩, ⟨67, true, (33647/250000)⟩, ⟨236, true, (121743/1000000)⟩, ⟨467, true, (134221/1000000)⟩, ⟨247, true, (182497/500000)⟩, ⟨478, true, (14167/100000)⟩, ⟨137, false, (579853/1000000)⟩, ⟨347, true, (198183/1000000)⟩, ⟨267, true, (10857/100000)⟩, ⟨468, true, (128953/1000000)⟩, ⟨169, true, (144231/1000000)⟩, ⟨167, true, (3961/31250)⟩, ⟨135, false, (874211/1000000)⟩, ⟨13, true, (340543/1000000)⟩, ⟨259, true, (171453/500000)⟩, ⟨34, true, (164253/500000)⟩, ⟨689, true, (179217/1000000)⟩, ⟨129, true, (57321/500000)⟩, ⟨345, true, (125789/1000000)⟩, ⟨248, true, (6911/50000)⟩, ⟨137, true, (309879/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 29, 32, 35, 41, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 53, 24, 34, 32, 33], ⟨347, false, (124299/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 54, 57, 60, 26, 27, 78], ⟨27, true, (144199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 55, 58, 61, 21, 78, 19], ⟨37, true, (363713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 53, 57, 59, 16, 54, 23], ⟨678, true, (57241/500000)⟩⟩, ⟨.polynomial 64, [29, 45], ⟨25, true, (191899/1000000)⟩⟩, ⟨.polynomial 41, [6, 80, 75], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 42, [81, 78, 19], ⟨48, true, (314953/1000000)⟩⟩, ⟨.polynomial 43, [81, 7, 60], ⟨15, true, (171469/500000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (171469/500000)⟩, ⟨48, true, (314953/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨678, true, (57241/500000)⟩, ⟨37, true, (363713/1000000)⟩, ⟨27, true, (144199/1000000)⟩, ⟨347, false, (124299/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [14, 76, 37], ⟨235, true, (1117/3125)⟩⟩, ⟨.polynomial 65, [15, 21, 72], ⟨237, true, (323313/1000000)⟩⟩, ⟨.polynomial 45, [16, 14, 72], ⟨239, true, (354499/1000000)⟩⟩, ⟨.polynomial 46, [81, 79, 13], ⟨245, true, (82273/250000)⟩⟩, ⟨.polynomial 0, [23, 73, 66], ⟨349, true, (384183/1000000)⟩⟩, ⟨.polynomial 48, [77, 76, 28], ⟨137, true, (19547/62500)⟩⟩, ⟨.polynomial 49, [78, 17, 65], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 50, [79, 77, 29], ⟨139, true, (330231/1000000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (330231/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (19547/62500)⟩, ⟨349, true, (384183/1000000)⟩, ⟨245, true, (82273/250000)⟩, ⟨239, true, (354499/1000000)⟩, ⟨237, true, (323313/1000000)⟩, ⟨235, true, (1117/3125)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [23, 70, 65], ⟨469, true, (320221/1000000)⟩⟩, ⟨.polynomial 2, [11, 38, 94, 86, 57], ⟨29, true, (113723/1000000)⟩⟩, ⟨.polynomial 53, [89, 87, 7, 41, 56], ⟨234, true, (129539/1000000)⟩⟩, ⟨.polynomial 4, [97, 84, 36, 10, 66], ⟨123, true, (6641/31250)⟩⟩, ⟨.polynomial 68, [37, 83, 17, 84, 30], ⟨36, true, (14119/125000)⟩⟩, ⟨.polynomial 5, [43, 6, 87, 86, 54], ⟨358, true, (3551/25000)⟩⟩, ⟨.polynomial 55, [3, 80, 10, 88, 54], ⟨248, true, (139387/1000000)⟩⟩, ⟨.polynomial 56, [89, 80, 10, 81, 55], ⟨489, true, (72513/500000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (72513/500000)⟩, ⟨248, true, (139387/1000000)⟩, ⟨358, true, (3551/25000)⟩, ⟨36, true, (14119/125000)⟩, ⟨123, true, (6641/31250)⟩, ⟨234, true, (129539/1000000)⟩, ⟨29, true, (113723/1000000)⟩, ⟨469, true, (320221/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [89, 82, 2, 84, 59], ⟨345, true, (3933/31250)⟩⟩, ⟨.polynomial 58, [42, 78, 17, 11, 41], ⟨17, true, (79457/500000)⟩⟩, ⟨.polynomial 66, [16, 80, 34, 87, 25], ⟨279, true, (128747/1000000)⟩⟩, ⟨.polynomial 12, [9, 82, 100, 96, 72], ⟨129, true, (57357/500000)⟩⟩, ⟨.polynomial 15, [93, 29, 20, 34, 45, 96, 75], ⟨126, true, (35833/200000)⟩⟩, ⟨.polynomial 59, [87, 35, 7, 99, 95, 97, 61], ⟨268, true, (54217/500000)⟩⟩, ⟨.polynomial 69, [98, 14, 58, 10, 48, 94, 46], ⟨269, true, (35401/250000)⟩⟩, ⟨.polynomial 61, [8, 93, 7, 37, 100, 34, 69], ⟨346, true, (126029/1000000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (126029/1000000)⟩, ⟨269, true, (35401/250000)⟩, ⟨268, true, (54217/500000)⟩, ⟨126, true, (35833/200000)⟩, ⟨129, true, (57357/500000)⟩, ⟨279, true, (128747/1000000)⟩, ⟨17, true, (79457/500000)⟩, ⟨345, true, (3933/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [49, 15, 16, 107, 105, 0, 78], ⟨146, true, (22783/125000)⟩⟩, ⟨.polynomial 20, [27, 85, 102, 107, 15, 92, 78], ⟨257, true, (123473/1000000)⟩⟩, ⟨.polynomial 63, [61, 96, 19, 17, 100, 48, 67], ⟨689, true, (180373/1000000)⟩⟩, ⟨.polynomial 22, [111, 85, 27, 96, 52, 87, 51], ⟨79, true, (129057/1000000)⟩⟩, ⟨.polynomial 23, [15, 111, 4], ⟨34, true, (331981/1000000)⟩⟩, ⟨.polynomial 24, [111, 11, 90], ⟨15, true, (172457/500000)⟩⟩, ⟨.polynomial 29, [4, 11, 90], ⟨259, true, (17261/50000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (172457/500000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (172457/500000)⟩, ⟨259, true, (17261/50000)⟩, ⟨15, true, (172457/500000)⟩, ⟨34, true, (331981/1000000)⟩, ⟨79, true, (129057/1000000)⟩, ⟨689, true, (180373/1000000)⟩, ⟨257, true, (123473/1000000)⟩, ⟨146, true, (22783/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨13, true, (172457/500000)⟩, ⟨259, true, (17261/50000)⟩, ⟨15, true, (172457/500000)⟩, ⟨34, true, (331981/1000000)⟩, ⟨79, true, (129057/1000000)⟩, ⟨689, true, (180373/1000000)⟩, ⟨146, true, (22783/125000)⟩, ⟨346, true, (126029/1000000)⟩, ⟨269, true, (35401/250000)⟩, ⟨268, true, (54217/500000)⟩, ⟨126, true, (35833/200000)⟩, ⟨129, true, (57357/500000)⟩, ⟨17, true, (79457/500000)⟩, ⟨345, true, (3933/31250)⟩, ⟨248, true, (139387/1000000)⟩, ⟨36, true, (14119/125000)⟩, ⟨469, true, (320221/1000000)⟩, ⟨139, true, (330231/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (19547/62500)⟩, ⟨245, true, (82273/250000)⟩, ⟨237, true, (323313/1000000)⟩, ⟨48, true, (314953/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨678, true, (57241/500000)⟩, ⟨37, true, (363713/1000000)⟩, ⟨27, true, (144199/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (35773/250000)⟩, ⟨67, true, (33647/250000)⟩, ⟨478, true, (14167/100000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 23, 24, 25, 26, 28, 30, 33, 34, 35, 36, 37, 38, 41, 42, 45, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [13], ⟨135, false, (27317/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 8, 81, 16, 13, 20, 62], ⟨167, true, (25557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [55, 9, 82, 17, 80, 19, 62], ⟨169, true, (145123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 71, 33, 18, 25, 74, 34], ⟨468, true, (129179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 62, 16, 83, 32, 77, 14], ⟨267, true, (54507/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 63, 17, 84, 8, 18, 77], ⟨347, true, (198721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [55, 64, 18, 85, 6, 5], ⟨137, false, (579189/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 65, 19, 86, 29, 70, 39], ⟨478, true, (141827/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (141827/1000000)⟩, ⟨137, false, (579189/1000000)⟩, ⟨347, true, (198721/1000000)⟩, ⟨267, true, (54507/500000)⟩, ⟨468, true, (129179/1000000)⟩, ⟨169, true, (145123/1000000)⟩, ⟨167, true, (25557/200000)⟩, ⟨135, false, (27317/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 65, 12, 87, 31, 28, 82], ⟨247, true, (36551/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 66, 13, 88, 89, 38, 25], ⟨467, true, (134813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [45, 35, 87, 40, 93, 31, 86], ⟨236, true, (61059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 45, 84, 0, 38, 37, 90], ⟨67, true, (136137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 18, 22, 87, 88, 83, 30], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [57, 69, 22, 23, 33, 78, 76], ⟨456, true, (28659/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 20, 83, 21, 97, 37, 96], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 73, 34, 54, 15, 17], ⟨17, true, (80049/500000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (80049/500000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (28659/200000)⟩, ⟨368, true, (4603/40000)⟩, ⟨67, true, (136137/1000000)⟩, ⟨236, true, (61059/500000)⟩, ⟨467, true, (134813/1000000)⟩, ⟨247, true, (36551/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 74, 35, 55, 53, 54], ⟨347, false, (247907/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 75, 78, 81, 40, 41, 99], ⟨27, true, (72293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 76, 79, 82, 21, 99, 18], ⟨37, true, (183381/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 74, 78, 80, 15, 75, 24], ⟨678, true, (4589/40000)⟩⟩, ⟨.polynomial 64, [43, 66], ⟨25, true, (192149/1000000)⟩⟩, ⟨.polynomial 41, [6, 101, 96], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 42, [102, 99, 18], ⟨48, true, (315179/1000000)⟩⟩, ⟨.polynomial 43, [102, 7, 81], ⟨15, true, (173049/500000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (173049/500000)⟩, ⟨48, true, (315179/1000000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨678, true, (4589/40000)⟩, ⟨37, true, (183381/500000)⟩, ⟨27, true, (72293/500000)⟩, ⟨347, false, (247907/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [13, 97, 58], ⟨235, true, (71563/200000)⟩⟩, ⟨.polynomial 65, [14, 20, 93], ⟨237, true, (81033/250000)⟩⟩, ⟨.polynomial 45, [15, 34, 93], ⟨239, true, (178361/500000)⟩⟩, ⟨.polynomial 46, [102, 100, 13], ⟨245, true, (65859/200000)⟩⟩, ⟨.polynomial 0, [22, 94, 87], ⟨349, true, (384721/1000000)⟩⟩, ⟨.polynomial 48, [98, 97, 27], ⟨137, true, (62757/200000)⟩⟩, ⟨.polynomial 49, [99, 17, 86], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 50, [100, 98, 28], ⟨139, true, (331123/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (331123/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (62757/200000)⟩, ⟨349, true, (384721/1000000)⟩, ⟨245, true, (65859/200000)⟩, ⟨239, true, (178361/500000)⟩, ⟨237, true, (81033/250000)⟩, ⟨235, true, (71563/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨139, true, (331123/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (62757/200000)⟩, ⟨349, true, (384721/1000000)⟩, ⟨245, true, (65859/200000)⟩, ⟨239, true, (178361/500000)⟩, ⟨237, true, (81033/250000)⟩, ⟨235, true, (71563/200000)⟩, ⟨15, true, (173049/500000)⟩, ⟨48, true, (315179/1000000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨678, true, (4589/40000)⟩, ⟨37, true, (183381/500000)⟩, ⟨27, true, (72293/500000)⟩, ⟨347, false, (247907/500000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (28659/200000)⟩, ⟨368, true, (4603/40000)⟩, ⟨67, true, (136137/1000000)⟩, ⟨236, true, (61059/500000)⟩, ⟨467, true, (134813/1000000)⟩, ⟨247, true, (36551/100000)⟩, ⟨478, true, (141827/1000000)⟩, ⟨137, false, (579189/1000000)⟩, ⟨169, true, (145123/1000000)⟩, ⟨135, false, (27317/31250)⟩, ⟨13, true, (172457/500000)⟩, ⟨259, true, (17261/50000)⟩, ⟨129, true, (57357/500000)⟩, ⟨345, true, (3933/31250)⟩, ⟨248, true, (139387/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 43, 45, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [21, 59, 54], ⟨469, true, (320813/1000000)⟩⟩, ⟨.polynomial 2, [11, 30, 83, 75, 46], ⟨29, true, (22751/200000)⟩⟩, ⟨.polynomial 53, [78, 76, 7, 33, 45], ⟨234, true, (26073/200000)⟩⟩, ⟨.polynomial 4, [86, 73, 30, 10, 55], ⟨123, true, (107221/500000)⟩⟩, ⟨.polynomial 68, [31, 72, 17, 73, 28], ⟨36, true, (114273/1000000)⟩⟩, ⟨.polynomial 5, [35, 6, 76, 75, 43], ⟨358, true, (17759/125000)⟩⟩, ⟨.polynomial 55, [3, 69, 10, 77, 43], ⟨248, true, (1397/10000)⟩⟩, ⟨.polynomial 56, [78, 69, 10, 70, 44], ⟨489, true, (145189/1000000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (145189/1000000)⟩, ⟨248, true, (1397/10000)⟩, ⟨358, true, (17759/125000)⟩, ⟨36, true, (114273/1000000)⟩, ⟨123, true, (107221/500000)⟩, ⟨234, true, (26073/200000)⟩, ⟨29, true, (22751/200000)⟩, ⟨469, true, (320813/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [78, 71, 2, 73, 48], ⟨345, true, (125867/1000000)⟩⟩, ⟨.polynomial 58, [36, 67, 17, 11, 35], ⟨17, true, (160931/1000000)⟩⟩, ⟨.polynomial 66, [16, 69, 32, 76, 25], ⟨279, true, (32339/250000)⟩⟩, ⟨.polynomial 12, [9, 71, 89, 85, 61], ⟨129, true, (4589/40000)⟩⟩, ⟨.polynomial 15, [82, 28, 20, 32, 39, 85, 64], ⟨126, true, (5633/31250)⟩⟩, ⟨.polynomial 59, [76, 33, 7, 88, 84, 86, 50], ⟨268, true, (108557/1000000)⟩⟩, ⟨.polynomial 69, [87, 14, 47, 10, 42, 83, 40], ⟨269, true, (2228/15625)⟩⟩, ⟨.polynomial 61, [8, 82, 7, 35, 89, 33, 58], ⟨346, true, (63083/500000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (63083/500000)⟩, ⟨269, true, (2228/15625)⟩, ⟨268, true, (108557/1000000)⟩, ⟨126, true, (5633/31250)⟩, ⟨129, true, (4589/40000)⟩, ⟨279, true, (32339/250000)⟩, ⟨17, true, (160931/1000000)⟩, ⟨345, true, (125867/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [43, 15, 16, 96, 94, 0, 67], ⟨146, true, (184309/1000000)⟩⟩, ⟨.polynomial 20, [27, 74, 91, 96, 15, 81, 67], ⟨257, true, (61741/500000)⟩⟩, ⟨.polynomial 63, [50, 85, 19, 17, 89, 43, 56], ⟨689, true, (90373/500000)⟩⟩, ⟨.polynomial 22, [100, 74, 27, 85, 46, 76, 45], ⟨79, true, (32467/250000)⟩⟩, ⟨.polynomial 23, [15, 100, 4], ⟨34, true, (333439/1000000)⟩⟩, ⟨.polynomial 24, [100, 11, 79], ⟨15, true, (346931/1000000)⟩⟩, ⟨.polynomial 29, [4, 11, 79], ⟨259, true, (172919/500000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (346931/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (346931/1000000)⟩, ⟨259, true, (172919/500000)⟩, ⟨15, true, (346931/1000000)⟩, ⟨34, true, (333439/1000000)⟩, ⟨79, true, (32467/250000)⟩, ⟨689, true, (90373/500000)⟩, ⟨257, true, (61741/500000)⟩, ⟨146, true, (184309/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [15], ⟨135, false, (874133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [78, 9, 105, 20, 15, 27, 86], ⟨167, true, (6411/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [79, 10, 106, 21, 104, 26, 86], ⟨169, true, (145521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 95, 46, 22, 36, 98, 50], ⟨468, true, (64661/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 86, 18, 107, 44, 101, 15], ⟨267, true, (4367/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 87, 19, 108, 8, 20, 101], ⟨347, true, (99467/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [79, 88, 20, 109, 6, 5], ⟨137, false, (578897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [80, 89, 21, 110, 40, 94, 63], ⟨478, true, (70929/500000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (70929/500000)⟩, ⟨137, false, (578897/1000000)⟩, ⟨347, true, (99467/500000)⟩, ⟨267, true, (4367/40000)⟩, ⟨468, true, (64661/500000)⟩, ⟨169, true, (145521/1000000)⟩, ⟨167, true, (6411/50000)⟩, ⟨135, false, (874133/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 89, 12, 111, 42, 36, 106], ⟨247, true, (91403/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 90, 13, 112, 113, 50, 32], ⟨467, true, (67499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [69, 46, 111, 53, 117, 40, 110], ⟨236, true, (61111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 69, 108, 0, 49, 48, 114], ⟨67, true, (136587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 19, 23, 111, 112, 107, 37], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [81, 93, 23, 24, 41, 102, 100], ⟨456, true, (8959/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [76, 21, 107, 22, 121, 48, 120], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 97, 41, 78, 15, 17], ⟨17, true, (161447/1000000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (161447/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (8959/62500)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136587/1000000)⟩, ⟨236, true, (61111/500000)⟩, ⟨467, true, (67499/500000)⟩, ⟨247, true, (91403/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨17, true, (161447/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (8959/62500)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136587/1000000)⟩, ⟨236, true, (61111/500000)⟩, ⟨467, true, (67499/500000)⟩, ⟨247, true, (91403/250000)⟩, ⟨478, true, (70929/500000)⟩, ⟨137, false, (578897/1000000)⟩, ⟨347, true, (99467/500000)⟩, ⟨267, true, (4367/40000)⟩, ⟨468, true, (64661/500000)⟩, ⟨169, true, (145521/1000000)⟩, ⟨167, true, (6411/50000)⟩, ⟨135, false, (874133/1000000)⟩, ⟨13, true, (346931/1000000)⟩, ⟨259, true, (172919/500000)⟩, ⟨34, true, (333439/1000000)⟩, ⟨689, true, (90373/500000)⟩, ⟨269, true, (2228/15625)⟩, ⟨129, true, (4589/40000)⟩, ⟨345, true, (125867/1000000)⟩, ⟨248, true, (1397/10000)⟩, ⟨137, true, (62757/200000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 28, 31, 33, 42, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 53, 24, 34, 32, 33], ⟨347, false, (495321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 54, 57, 60, 26, 27, 78], ⟨27, true, (28927/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 55, 58, 61, 20, 78, 18], ⟨37, true, (46009/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 53, 57, 59, 15, 54, 22], ⟨678, true, (1794/15625)⟩⟩, ⟨.polynomial 64, [29, 45], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 41, [6, 80, 75], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 42, [81, 78, 18], ⟨48, true, (157661/500000)⟩⟩, ⟨.polynomial 43, [81, 7, 60], ⟨15, true, (347447/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (347447/1000000)⟩, ⟨48, true, (157661/500000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨678, true, (1794/15625)⟩, ⟨37, true, (46009/125000)⟩, ⟨27, true, (28927/200000)⟩, ⟨347, false, (495321/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [13, 76, 37], ⟨235, true, (357919/1000000)⟩⟩, ⟨.polynomial 65, [14, 20, 72], ⟨237, true, (324397/1000000)⟩⟩, ⟨.polynomial 45, [15, 30, 72], ⟨239, true, (178907/500000)⟩⟩, ⟨.polynomial 46, [81, 79, 13], ⟨245, true, (5146/15625)⟩⟩, ⟨.polynomial 0, [22, 73, 66], ⟨349, true, (192467/500000)⟩⟩, ⟨.polynomial 48, [77, 76, 27], ⟨137, true, (15711/50000)⟩⟩, ⟨.polynomial 49, [78, 17, 65], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 50, [79, 77, 28], ⟨139, true, (331521/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (331521/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨137, true, (15711/50000)⟩, ⟨349, true, (192467/500000)⟩, ⟨245, true, (5146/15625)⟩, ⟨239, true, (178907/500000)⟩, ⟨237, true, (324397/1000000)⟩, ⟨235, true, (357919/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [22, 70, 65], ⟨469, true, (160499/500000)⟩⟩, ⟨.polynomial 2, [11, 38, 94, 86, 57], ⟨29, true, (711/6250)⟩⟩, ⟨.polynomial 53, [89, 87, 7, 41, 56], ⟨234, true, (65333/500000)⟩⟩, ⟨.polynomial 4, [97, 84, 35, 10, 66], ⟨123, true, (107653/500000)⟩⟩, ⟨.polynomial 68, [36, 83, 17, 84, 29], ⟨36, true, (22973/200000)⟩⟩, ⟨.polynomial 5, [43, 6, 87, 86, 54], ⟨358, true, (142077/1000000)⟩⟩, ⟨.polynomial 55, [3, 80, 10, 88, 54], ⟨248, true, (69903/500000)⟩⟩, ⟨.polynomial 56, [89, 80, 10, 81, 55], ⟨489, true, (72627/500000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (72627/500000)⟩, ⟨248, true, (69903/500000)⟩, ⟨358, true, (142077/1000000)⟩, ⟨36, true, (22973/200000)⟩, ⟨123, true, (107653/500000)⟩, ⟨234, true, (65333/500000)⟩, ⟨29, true, (711/6250)⟩, ⟨469, true, (160499/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [89, 82, 2, 84, 59], ⟨345, true, (125869/1000000)⟩⟩, ⟨.polynomial 58, [41, 78, 17, 11, 40], ⟨17, true, (32361/200000)⟩⟩, ⟨.polynomial 66, [16, 80, 33, 87, 25], ⟨279, true, (64777/500000)⟩⟩, ⟨.polynomial 15, [92, 28, 19, 32, 43, 95, 74], ⟨126, true, (36141/200000)⟩⟩, ⟨.polynomial 59, [86, 33, 6, 98, 94, 96, 60], ⟨268, true, (10859/100000)⟩⟩, ⟨.polynomial 69, [97, 13, 57, 9, 46, 93, 44], ⟨269, true, (71493/500000)⟩⟩, ⟨.polynomial 61, [7, 92, 6, 35, 99, 33, 68], ⟨346, true, (25241/200000)⟩⟩, ⟨.polynomial 67, [47, 14, 15, 106, 104, 0, 77], ⟨146, true, (92607/500000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (92607/500000)⟩, ⟨346, true, (25241/200000)⟩, ⟨269, true, (71493/500000)⟩, ⟨268, true, (10859/100000)⟩, ⟨126, true, (36141/200000)⟩, ⟨279, true, (64777/500000)⟩, ⟨17, true, (32361/200000)⟩, ⟨345, true, (125869/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 20, [26, 84, 101, 106, 14, 91, 77], ⟨257, true, (123483/1000000)⟩⟩, ⟨.polynomial 63, [60, 95, 18, 16, 99, 46, 66], ⟨689, true, (1447/8000)⟩⟩, ⟨.polynomial 22, [110, 84, 26, 95, 50, 86, 49], ⟨79, true, (130227/1000000)⟩⟩, ⟨.polynomial 23, [14, 110, 4], ⟨34, true, (33407/100000)⟩⟩, ⟨.polynomial 24, [110, 10, 89], ⟨15, true, (69561/200000)⟩⟩, ⟨.polynomial 29, [4, 10, 89], ⟨259, true, (346037/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (69561/200000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (874131/1000000)⟩⟩]
def state40 : List Endpoint := [⟨135, false, (874131/1000000)⟩, ⟨13, true, (69561/200000)⟩, ⟨259, true, (346037/1000000)⟩, ⟨15, true, (69561/200000)⟩, ⟨34, true, (33407/100000)⟩, ⟨79, true, (130227/1000000)⟩, ⟨689, true, (1447/8000)⟩, ⟨257, true, (123483/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨135, false, (874131/1000000)⟩, ⟨13, true, (69561/200000)⟩, ⟨259, true, (346037/1000000)⟩, ⟨15, true, (69561/200000)⟩, ⟨34, true, (33407/100000)⟩, ⟨79, true, (130227/1000000)⟩, ⟨689, true, (1447/8000)⟩, ⟨146, true, (92607/500000)⟩, ⟨346, true, (25241/200000)⟩, ⟨269, true, (71493/500000)⟩, ⟨268, true, (10859/100000)⟩, ⟨126, true, (36141/200000)⟩, ⟨17, true, (32361/200000)⟩, ⟨345, true, (125869/1000000)⟩, ⟨248, true, (69903/500000)⟩, ⟨36, true, (22973/200000)⟩, ⟨29, true, (711/6250)⟩, ⟨469, true, (160499/500000)⟩, ⟨139, true, (331521/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨137, true, (15711/50000)⟩, ⟨245, true, (5146/15625)⟩, ⟨237, true, (324397/1000000)⟩, ⟨48, true, (157661/500000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨678, true, (1794/15625)⟩, ⟨37, true, (46009/125000)⟩, ⟨27, true, (28927/200000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (8959/62500)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136587/1000000)⟩, ⟨478, true, (70929/500000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 23, 24, 25, 26, 28, 30, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 48, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [52, 8, 79, 15, 12, 20, 60], ⟨167, true, (25681/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [53, 9, 80, 16, 78, 19, 60], ⟨169, true, (145699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 69, 34, 17, 25, 72, 35], ⟨468, true, (25877/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 60, 15, 81, 32, 75, 14], ⟨267, true, (109239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 61, 16, 82, 8, 17, 75], ⟨347, true, (12439/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [54, 62, 17, 83, 6, 5], ⟨137, false, (144693/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 63, 18, 84, 29, 68, 40], ⟨478, true, (141879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 63, 12, 85, 31, 28, 80], ⟨247, true, (365639/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (365639/1000000)⟩, ⟨478, true, (141879/1000000)⟩, ⟨137, false, (144693/250000)⟩, ⟨347, true, (12439/62500)⟩, ⟨267, true, (109239/1000000)⟩, ⟨468, true, (25877/200000)⟩, ⟨169, true, (145699/1000000)⟩, ⟨167, true, (25681/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 64, 13, 86, 87, 38, 25], ⟨467, true, (135061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 35, 85, 41, 91, 31, 84], ⟨236, true, (24451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 46, 82, 0, 38, 37, 88], ⟨67, true, (68379/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [56, 66, 21, 22, 32, 75, 73], ⟨456, true, (143357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 19, 80, 20, 94, 36, 93], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 70, 33, 54, 14, 16], ⟨17, true, (162027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 71, 34, 55, 53, 54], ⟨347, false, (247557/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 72, 75, 78, 39, 40, 96], ⟨27, true, (72321/500000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (72321/500000)⟩, ⟨347, false, (247557/500000)⟩, ⟨17, true, (162027/1000000)⟩, ⟨26, true, (3767/31250)⟩, ⟨456, true, (143357/1000000)⟩, ⟨67, true, (68379/500000)⟩, ⟨236, true, (24451/200000)⟩, ⟨467, true, (135061/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 73, 76, 79, 20, 96, 17], ⟨37, true, (368639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 71, 75, 77, 14, 72, 23], ⟨678, true, (2297/20000)⟩⟩, ⟨.polynomial 64, [42, 64], ⟨25, true, (96093/500000)⟩⟩, ⟨.polynomial 41, [6, 98, 93], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 42, [99, 96, 17], ⟨48, true, (63077/200000)⟩⟩, ⟨.polynomial 43, [99, 7, 78], ⟨15, true, (348027/1000000)⟩⟩, ⟨.polynomial 44, [12, 94, 58], ⟨235, true, (5593/15625)⟩⟩, ⟨.polynomial 65, [13, 19, 90], ⟨237, true, (162247/500000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (162247/500000)⟩, ⟨235, true, (5593/15625)⟩, ⟨15, true, (348027/1000000)⟩, ⟨48, true, (63077/200000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨678, true, (2297/20000)⟩, ⟨37, true, (368639/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [14, 33, 90], ⟨239, true, (358241/1000000)⟩⟩, ⟨.polynomial 46, [99, 97, 13], ⟨245, true, (329357/1000000)⟩⟩, ⟨.polynomial 0, [21, 91, 84], ⟨349, true, (6016/15625)⟩⟩, ⟨.polynomial 48, [95, 94, 26], ⟨137, true, (62881/200000)⟩⟩, ⟨.polynomial 50, [96, 94, 26], ⟨139, true, (331699/1000000)⟩⟩, ⟨.polynomial 51, [20, 87, 82], ⟨469, true, (321061/1000000)⟩⟩, ⟨.polynomial 53, [105, 103, 5, 44, 74], ⟨234, true, (65389/500000)⟩⟩, ⟨.polynomial 4, [113, 100, 32, 8, 82], ⟨123, true, (53919/250000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (53919/250000)⟩, ⟨234, true, (65389/500000)⟩, ⟨469, true, (321061/1000000)⟩, ⟨139, true, (331699/1000000)⟩, ⟨137, true, (62881/200000)⟩, ⟨349, true, (6016/15625)⟩, ⟨245, true, (329357/1000000)⟩, ⟨239, true, (358241/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨123, true, (53919/250000)⟩, ⟨234, true, (65389/500000)⟩, ⟨469, true, (321061/1000000)⟩, ⟨139, true, (331699/1000000)⟩, ⟨137, true, (62881/200000)⟩, ⟨349, true, (6016/15625)⟩, ⟨245, true, (329357/1000000)⟩, ⟨237, true, (162247/500000)⟩, ⟨15, true, (348027/1000000)⟩, ⟨48, true, (63077/200000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨678, true, (2297/20000)⟩, ⟨37, true, (368639/1000000)⟩, ⟨27, true, (72321/500000)⟩, ⟨347, false, (247557/500000)⟩, ⟨26, true, (3767/31250)⟩, ⟨456, true, (143357/1000000)⟩, ⟨67, true, (68379/500000)⟩, ⟨236, true, (24451/200000)⟩, ⟨247, true, (365639/1000000)⟩, ⟨478, true, (141879/1000000)⟩, ⟨137, false, (144693/250000)⟩, ⟨169, true, (145699/1000000)⟩, ⟨135, false, (874131/1000000)⟩, ⟨13, true, (69561/200000)⟩, ⟨259, true, (346037/1000000)⟩, ⟨345, true, (125869/1000000)⟩, ⟨29, true, (711/6250)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 30, 32, 33, 34, 45, 48, 51, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [25, 63, 13, 64, 22], ⟨36, true, (115121/1000000)⟩⟩, ⟨.polynomial 5, [28, 30, 67, 66, 38], ⟨358, true, (71039/500000)⟩⟩, ⟨.polynomial 55, [3, 60, 8, 68, 38], ⟨248, true, (34961/250000)⟩⟩, ⟨.polynomial 56, [69, 60, 8, 61, 39], ⟨489, true, (145281/1000000)⟩⟩, ⟨.polynomial 58, [29, 57, 12, 8, 28], ⟨17, true, (8109/50000)⟩⟩, ⟨.polynomial 66, [12, 59, 25, 66, 20], ⟨279, true, (129631/1000000)⟩⟩, ⟨.polynomial 15, [71, 22, 14, 25, 31, 74, 53], ⟨126, true, (45223/250000)⟩⟩, ⟨.polynomial 59, [65, 26, 5, 77, 73, 75, 43], ⟨268, true, (108601/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (108601/1000000)⟩, ⟨126, true, (45223/250000)⟩, ⟨279, true, (129631/1000000)⟩, ⟨17, true, (8109/50000)⟩, ⟨489, true, (145281/1000000)⟩, ⟨248, true, (34961/250000)⟩, ⟨358, true, (71039/500000)⟩, ⟨36, true, (115121/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [76, 11, 40, 8, 34, 72, 32], ⟨269, true, (143149/1000000)⟩⟩, ⟨.polynomial 61, [6, 71, 5, 28, 78, 39, 50], ⟨346, true, (126219/1000000)⟩⟩, ⟨.polynomial 20, [20, 62, 79, 84, 38, 69, 56], ⟨257, true, (30871/250000)⟩⟩, ⟨.polynomial 63, [42, 73, 40, 13, 77, 34, 48], ⟨689, true, (45231/250000)⟩⟩, ⟨.polynomial 22, [88, 62, 20, 73, 37, 64, 36], ⟨79, true, (65191/500000)⟩⟩, ⟨.polynomial 23, [12, 88, 3], ⟨34, true, (16717/50000)⟩⟩, ⟨.polynomial 24, [88, 9, 67], ⟨15, true, (17409/50000)⟩⟩, ⟨.polynomial 29, [4, 9, 67], ⟨259, true, (69223/200000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (69223/200000)⟩, ⟨15, true, (17409/50000)⟩, ⟨34, true, (16717/50000)⟩, ⟨79, true, (65191/500000)⟩, ⟨689, true, (45231/250000)⟩, ⟨257, true, (30871/250000)⟩, ⟨346, true, (126219/1000000)⟩, ⟨269, true, (143149/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 38, [1], ⟨13, true, (17409/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 7, 92, 16, 12, 21, 73], ⟨167, true, (25697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [66, 8, 93, 17, 91, 21, 73], ⟨169, true, (145777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 82, 37, 18, 28, 85, 40], ⟨468, true, (64707/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 73, 15, 94, 36, 88, 13], ⟨267, true, (54633/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 74, 16, 95, 7, 48, 88], ⟨347, true, (99531/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [67, 75, 17, 96, 5, 46], ⟨137, false, (578719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [68, 76, 18, 97, 32, 81, 54], ⟨478, true, (141887/1000000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (141887/1000000)⟩, ⟨137, false, (578719/1000000)⟩, ⟨347, true, (99531/500000)⟩, ⟨267, true, (54633/500000)⟩, ⟨468, true, (64707/500000)⟩, ⟨169, true, (145777/1000000)⟩, ⟨167, true, (25697/200000)⟩, ⟨13, true, (17409/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [68, 76, 11, 98, 34, 30, 93], ⟨247, true, (365647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 77, 12, 99, 100, 42, 27], ⟨467, true, (33771/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [60, 38, 98, 44, 104, 33, 97], ⟨236, true, (122267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [70, 60, 95, 0, 41, 40, 101], ⟨67, true, (13683/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [70, 79, 20, 21, 34, 88, 86], ⟨456, true, (143361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [53, 82, 33, 67, 12, 14], ⟨17, true, (6491/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [54, 83, 34, 68, 66, 67], ⟨347, false, (247513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [71, 84, 87, 90, 41, 42, 108], ⟨27, true, (144643/1000000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (144643/1000000)⟩, ⟨347, false, (247513/500000)⟩, ⟨17, true, (6491/40000)⟩, ⟨456, true, (143361/1000000)⟩, ⟨67, true, (13683/100000)⟩, ⟨236, true, (122267/1000000)⟩, ⟨467, true, (33771/250000)⟩, ⟨247, true, (365647/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨27, true, (144643/1000000)⟩, ⟨347, false, (247513/500000)⟩, ⟨17, true, (6491/40000)⟩, ⟨456, true, (143361/1000000)⟩, ⟨67, true, (13683/100000)⟩, ⟨236, true, (122267/1000000)⟩, ⟨467, true, (33771/250000)⟩, ⟨247, true, (365647/1000000)⟩, ⟨478, true, (141887/1000000)⟩, ⟨137, false, (578719/1000000)⟩, ⟨347, true, (99531/500000)⟩, ⟨267, true, (54633/500000)⟩, ⟨468, true, (64707/500000)⟩, ⟨169, true, (145777/1000000)⟩, ⟨167, true, (25697/200000)⟩, ⟨13, true, (17409/50000)⟩, ⟨259, true, (69223/200000)⟩, ⟨34, true, (16717/50000)⟩, ⟨689, true, (45231/250000)⟩, ⟨257, true, (30871/250000)⟩, ⟨269, true, (143149/1000000)⟩, ⟨248, true, (34961/250000)⟩, ⟨358, true, (71039/500000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (874131/1000000)⟩, ⟨345, true, (125869/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 29, 30, 42, 48, 56, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 50, 53, 56, 17, 73, 15], ⟨37, true, (368881/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 48, 52, 54, 13, 49, 19], ⟨678, true, (7179/62500)⟩⟩, ⟨.polynomial 42, [74, 71, 14], ⟨48, true, (157707/500000)⟩⟩, ⟨.polynomial 43, [74, 5, 53], ⟨15, true, (13931/40000)⟩⟩, ⟨.polynomial 44, [9, 69, 35], ⟨235, true, (89491/250000)⟩⟩, ⟨.polynomial 65, [10, 16, 65], ⟨237, true, (324533/1000000)⟩⟩, ⟨.polynomial 45, [11, 26, 65], ⟨239, true, (22401/62500)⟩⟩, ⟨.polynomial 46, [74, 72, 10], ⟨245, true, (329361/1000000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (329361/1000000)⟩, ⟨239, true, (22401/62500)⟩, ⟨237, true, (324533/1000000)⟩, ⟨235, true, (89491/250000)⟩, ⟨15, true, (13931/40000)⟩, ⟨48, true, (157707/500000)⟩, ⟨678, true, (7179/62500)⟩, ⟨37, true, (368881/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 0, [18, 66, 59], ⟨349, true, (192531/500000)⟩⟩, ⟨.polynomial 48, [70, 69, 23], ⟨137, true, (62897/200000)⟩⟩, ⟨.polynomial 50, [71, 69, 23], ⟨139, true, (331777/1000000)⟩⟩, ⟨.polynomial 51, [17, 62, 57], ⟨469, true, (80271/250000)⟩⟩, ⟨.polynomial 53, [80, 78, 5, 33, 51], ⟨234, true, (130821/1000000)⟩⟩, ⟨.polynomial 4, [87, 75, 28, 8, 57], ⟨123, true, (107917/500000)⟩⟩, ⟨.polynomial 68, [29, 74, 13, 75, 23], ⟨36, true, (115231/1000000)⟩⟩, ⟨.polynomial 55, [2, 70, 7, 78, 49], ⟨248, true, (139859/1000000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (139859/1000000)⟩, ⟨36, true, (115231/1000000)⟩, ⟨123, true, (107917/500000)⟩, ⟨234, true, (130821/1000000)⟩, ⟨469, true, (80271/250000)⟩, ⟨139, true, (331777/1000000)⟩, ⟨137, true, (62897/200000)⟩, ⟨349, true, (192531/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 56, [79, 70, 7, 71, 50], ⟨489, true, (145293/1000000)⟩⟩, ⟨.polynomial 58, [32, 67, 13, 7, 42], ⟨17, true, (162341/1000000)⟩⟩, ⟨.polynomial 66, [12, 69, 25, 76, 19], ⟨279, true, (129663/1000000)⟩⟩, ⟨.polynomial 15, [81, 43, 15, 24, 34, 84, 63], ⟨126, true, (180971/1000000)⟩⟩, ⟨.polynomial 59, [75, 25, 42, 87, 83, 85, 54], ⟨268, true, (27151/250000)⟩⟩, ⟨.polynomial 69, [86, 10, 51, 7, 37, 82, 46], ⟨269, true, (143217/1000000)⟩⟩, ⟨.polynomial 61, [6, 81, 5, 27, 88, 50, 61], ⟨346, true, (7889/62500)⟩⟩, ⟨.polynomial 63, [52, 82, 50, 11, 86, 36, 58], ⟨689, true, (11309/62500)⟩⟩]
def state51 : List Endpoint := [⟨689, true, (11309/62500)⟩, ⟨346, true, (7889/62500)⟩, ⟨269, true, (143217/1000000)⟩, ⟨268, true, (27151/250000)⟩, ⟨126, true, (180971/1000000)⟩, ⟨279, true, (129663/1000000)⟩, ⟨17, true, (162341/1000000)⟩, ⟨489, true, (145293/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [9, 96, 1], ⟨34, true, (66891/200000)⟩⟩, ⟨.polynomial 24, [96, 7, 75], ⟨15, true, (348341/1000000)⟩⟩, ⟨.polynomial 29, [45, 7, 75], ⟨259, true, (346147/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (348341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [73, 5, 100, 13, 10, 18, 81], ⟨167, true, (128519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [74, 6, 101, 14, 99, 18, 81], ⟨169, true, (14581/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 90, 34, 15, 27, 93, 38], ⟨468, true, (129427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 81, 13, 102, 55, 96, 11], ⟨267, true, (109277/1000000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (109277/1000000)⟩, ⟨468, true, (129427/1000000)⟩, ⟨169, true, (14581/100000)⟩, ⟨167, true, (128519/1000000)⟩, ⟨13, true, (348341/1000000)⟩, ⟨259, true, (346147/1000000)⟩, ⟨15, true, (348341/1000000)⟩, ⟨34, true, (66891/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨267, true, (109277/1000000)⟩, ⟨468, true, (129427/1000000)⟩, ⟨169, true, (14581/100000)⟩, ⟨167, true, (128519/1000000)⟩, ⟨13, true, (348341/1000000)⟩, ⟨259, true, (346147/1000000)⟩, ⟨15, true, (348341/1000000)⟩, ⟨34, true, (66891/200000)⟩, ⟨689, true, (11309/62500)⟩, ⟨269, true, (143217/1000000)⟩, ⟨268, true, (27151/250000)⟩, ⟨126, true, (180971/1000000)⟩, ⟨17, true, (162341/1000000)⟩, ⟨248, true, (139859/1000000)⟩, ⟨137, true, (62897/200000)⟩, ⟨245, true, (329361/1000000)⟩, ⟨237, true, (324533/1000000)⟩, ⟨48, true, (157707/500000)⟩, ⟨678, true, (7179/62500)⟩, ⟨37, true, (368881/1000000)⟩, ⟨27, true, (144643/1000000)⟩, ⟨67, true, (13683/100000)⟩, ⟨358, true, (71039/500000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (874131/1000000)⟩, ⟨345, true, (125869/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨148, true, (54389/250000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (142697/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 22, 24, 26, 29, 30, 31, 32, 36, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 48, 12, 68, 7, 26, 62], ⟨347, true, (99539/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [43, 49, 13, 69, 5, 26], ⟨137, false, (72337/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [44, 50, 14, 70, 19, 55, 30], ⟨478, true, (35473/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [34, 21, 70, 24, 74, 19, 69], ⟨236, true, (3821/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 34, 67, 0, 24, 23, 72], ⟨67, true, (6843/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [44, 51, 15, 16, 20, 60, 58], ⟨456, true, (71681/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [31, 54, 20, 41, 10, 12], ⟨17, true, (81191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 55, 58, 61, 14, 77, 11], ⟨37, true, (73797/200000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (73797/200000)⟩, ⟨17, true, (81191/500000)⟩, ⟨456, true, (71681/500000)⟩, ⟨67, true, (6843/50000)⟩, ⟨236, true, (3821/31250)⟩, ⟨478, true, (35473/250000)⟩, ⟨137, false, (72337/125000)⟩, ⟨347, true, (99539/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 53, 57, 59, 9, 54, 16], ⟨678, true, (114869/1000000)⟩⟩, ⟨.polynomial 42, [78, 76, 10], ⟨48, true, (315427/1000000)⟩⟩, ⟨.polynomial 43, [78, 3, 58], ⟨15, true, (174191/500000)⟩⟩, ⟨.polynomial 44, [7, 74, 41], ⟨235, true, (357969/1000000)⟩⟩, ⟨.polynomial 65, [8, 12, 70], ⟨237, true, (324549/1000000)⟩⟩, ⟨.polynomial 45, [9, 22, 70], ⟨239, true, (358489/1000000)⟩⟩, ⟨.polynomial 46, [79, 77, 8], ⟨245, true, (164681/500000)⟩⟩, ⟨.polynomial 0, [14, 71, 64], ⟨349, true, (192539/500000)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (192539/500000)⟩, ⟨245, true, (164681/500000)⟩, ⟨239, true, (358489/1000000)⟩, ⟨237, true, (324549/1000000)⟩, ⟨235, true, (357969/1000000)⟩, ⟨15, true, (174191/500000)⟩, ⟨48, true, (315427/1000000)⟩, ⟨678, true, (114869/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [75, 74, 19], ⟨137, true, (314519/1000000)⟩⟩, ⟨.polynomial 50, [76, 74, 19], ⟨139, true, (33181/100000)⟩⟩, ⟨.polynomial 53, [84, 82, 4, 31, 56], ⟨234, true, (130839/1000000)⟩⟩, ⟨.polynomial 4, [90, 79, 23, 7, 62], ⟨123, true, (107951/500000)⟩⟩, ⟨.polynomial 68, [24, 78, 12, 79, 18], ⟨36, true, (57639/500000)⟩⟩, ⟨.polynomial 55, [2, 74, 6, 82, 54], ⟨248, true, (27973/200000)⟩⟩, ⟨.polynomial 56, [83, 74, 6, 75, 55], ⟨489, true, (72649/500000)⟩⟩, ⟨.polynomial 58, [27, 71, 12, 6, 48], ⟨17, true, (16241/100000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (16241/100000)⟩, ⟨489, true, (72649/500000)⟩, ⟨248, true, (27973/200000)⟩, ⟨36, true, (57639/500000)⟩, ⟨123, true, (107951/500000)⟩, ⟨234, true, (130839/1000000)⟩, ⟨139, true, (33181/100000)⟩, ⟨137, true, (314519/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨17, true, (16241/100000)⟩, ⟨489, true, (72649/500000)⟩, ⟨248, true, (27973/200000)⟩, ⟨36, true, (57639/500000)⟩, ⟨123, true, (107951/500000)⟩, ⟨139, true, (33181/100000)⟩, ⟨137, true, (314519/1000000)⟩, ⟨245, true, (164681/500000)⟩, ⟨237, true, (324549/1000000)⟩, ⟨15, true, (174191/500000)⟩, ⟨48, true, (315427/1000000)⟩, ⟨678, true, (114869/1000000)⟩, ⟨67, true, (6843/50000)⟩, ⟨236, true, (3821/31250)⟩, ⟨478, true, (35473/250000)⟩, ⟨13, true, (348341/1000000)⟩, ⟨259, true, (346147/1000000)⟩, ⟨358, true, (71039/500000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (874131/1000000)⟩, ⟨345, true, (125869/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52767327461/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 14, 15, 19, 20, 21, 28, 29, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 15, [51, 19, 9, 13, 15, 54, 34], ⟨126, true, (36201/200000)⟩⟩, ⟨.polynomial 59, [45, 14, 18, 57, 53, 55, 27], ⟨268, true, (54303/500000)⟩⟩, ⟨.polynomial 69, [56, 7, 25, 6, 18, 52, 22], ⟨269, true, (71623/500000)⟩⟩, ⟨.polynomial 61, [5, 51, 4, 16, 58, 25, 33], ⟨346, true, (63113/500000)⟩⟩, ⟨.polynomial 22, [65, 40, 13, 51, 19, 42, 24], ⟨79, true, (130477/1000000)⟩⟩, ⟨.polynomial 23, [8, 65, 1], ⟨34, true, (41813/125000)⟩⟩, ⟨.polynomial 24, [65, 6, 45], ⟨15, true, (34841/100000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (34841/100000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (34841/100000)⟩, ⟨15, true, (34841/100000)⟩, ⟨34, true, (41813/125000)⟩, ⟨79, true, (130477/1000000)⟩, ⟨346, true, (63113/500000)⟩, ⟨269, true, (71623/500000)⟩, ⟨268, true, (54303/500000)⟩, ⟨126, true, (36201/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [43, 4, 68, 11, 8, 14, 50], ⟨167, true, (128533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 58, 21, 12, 19, 61, 23], ⟨468, true, (16179/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 49, 10, 69, 29, 64, 9], ⟨267, true, (54641/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 50, 11, 70, 5, 32, 64], ⟨347, true, (39817/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [45, 51, 12, 71, 4, 32], ⟨137, false, (578687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [45, 51, 8, 72, 31, 20, 68], ⟨247, true, (365651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [38, 25, 72, 26, 76, 22, 71], ⟨236, true, (61137/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [46, 52, 13, 14, 22, 61, 59], ⟨456, true, (143363/1000000)⟩⟩]
def state57 : List Endpoint := [⟨456, true, (143363/1000000)⟩, ⟨236, true, (61137/500000)⟩, ⟨247, true, (365651/1000000)⟩, ⟨137, false, (578687/1000000)⟩, ⟨347, true, (39817/200000)⟩, ⟨267, true, (54641/500000)⟩, ⟨468, true, (16179/125000)⟩, ⟨167, true, (128533/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨456, true, (143363/1000000)⟩, ⟨236, true, (61137/500000)⟩, ⟨247, true, (365651/1000000)⟩, ⟨137, false, (578687/1000000)⟩, ⟨347, true, (39817/200000)⟩, ⟨267, true, (54641/500000)⟩, ⟨468, true, (16179/125000)⟩, ⟨167, true, (128533/1000000)⟩, ⟨13, true, (34841/100000)⟩, ⟨15, true, (34841/100000)⟩, ⟨34, true, (41813/125000)⟩, ⟨269, true, (71623/500000)⟩, ⟨248, true, (27973/200000)⟩, ⟨137, true, (314519/1000000)⟩, ⟨135, false, (874131/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 18, 22, 36, 38, 42, 43, 44, 45, 46, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 22, 13, 18, 8, 9], ⟨17, true, (40607/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 23, 14, 19, 17, 18], ⟨347, false, (123743/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 24, 27, 30, 12, 45, 10], ⟨37, true, (369029/1000000)⟩⟩, ⟨.polynomial 42, [45, 43, 9], ⟨48, true, (39429/125000)⟩⟩, ⟨.polynomial 43, [45, 3, 26], ⟨15, true, (87107/250000)⟩⟩, ⟨.polynomial 65, [6, 10, 37], ⟨237, true, (81139/250000)⟩⟩, ⟨.polynomial 45, [7, 17, 37], ⟨239, true, (8963/25000)⟩⟩, ⟨.polynomial 46, [45, 43, 7], ⟨245, true, (329363/1000000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (329363/1000000)⟩, ⟨239, true, (8963/25000)⟩, ⟨237, true, (81139/250000)⟩, ⟨15, true, (87107/250000)⟩, ⟨48, true, (39429/125000)⟩, ⟨37, true, (369029/1000000)⟩, ⟨347, false, (123743/250000)⟩, ⟨17, true, (40607/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 0, [12, 38, 31], ⟨349, true, (77017/200000)⟩⟩, ⟨.polynomial 48, [42, 41, 16], ⟨137, true, (314533/1000000)⟩⟩, ⟨.polynomial 53, [49, 47, 3, 22, 30], ⟨234, true, (65423/500000)⟩⟩, ⟨.polynomial 68, [19, 43, 8, 44, 14], ⟨36, true, (57649/500000)⟩⟩, ⟨.polynomial 55, [1, 39, 4, 47, 28], ⟨248, true, (139867/1000000)⟩⟩, ⟨.polynomial 56, [48, 39, 4, 40, 29], ⟨489, true, (1453/10000)⟩⟩, ⟨.polynomial 58, [22, 36, 9, 4, 28], ⟨17, true, (4061/25000)⟩⟩, ⟨.polynomial 66, [9, 38, 17, 45, 13], ⟨279, true, (64841/500000)⟩⟩]
def state59 : List Endpoint := [⟨279, true, (64841/500000)⟩, ⟨17, true, (4061/25000)⟩, ⟨489, true, (1453/10000)⟩, ⟨248, true, (139867/1000000)⟩, ⟨36, true, (57649/500000)⟩, ⟨234, true, (65423/500000)⟩, ⟨137, true, (314533/1000000)⟩, ⟨349, true, (77017/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨279, true, (64841/500000)⟩, ⟨17, true, (4061/25000)⟩, ⟨489, true, (1453/10000)⟩, ⟨248, true, (139867/1000000)⟩, ⟨36, true, (57649/500000)⟩, ⟨237, true, (81139/250000)⟩, ⟨48, true, (39429/125000)⟩, ⟨236, true, (61137/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 10, 12, 17, 31, 36, 37, 38, 40, 41, 45, 47, 50, 53, 57, 58] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [3, 15, 2, 7, 17, 8, 9], ⟨346, true, (126227/1000000)⟩⟩, ⟨.polynomial 24, [19, 2, 12], ⟨15, true, (8711/25000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (8711/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [13, 2, 22, 7, 1, 19, 17], ⟨156, true, (336313/1000000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (336313/1000000)⟩, ⟨13, true, (8711/25000)⟩, ⟨15, true, (8711/25000)⟩, ⟨346, true, (126227/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-8711/25000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-39429/125000),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-336313/1000000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-81139/250000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-64841/500000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (8711/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((8711/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (39429/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((39429/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (336313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((336313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (81139/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((81139/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (64841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((64841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(253103/500000)), ((529671/1000000),(220/251)), ((85123/200000),(220/251)), ((529671/1000000),(220/251)), ((130261/250000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(295991/500000)), ((116203/500000),(161721/250000)), ((69039/125000),(220/251)), ((702049/1000000),1), ((31/251),(561063/1000000)), ((31/251),(508989/1000000)), ((751471/1000000),1)]

def cutGroup0 : List Cut := [⟨0,5,true,(130261/250000)⟩, ⟨1,3,true,(85123/200000)⟩, ⟨1,11,false,(561063/1000000)⟩, ⟨2,13,true,(751471/1000000)⟩, ⟨3,7,false,(295991/500000)⟩, ⟨4,1,false,(253103/500000)⟩, ⟨5,8,true,(116203/500000)⟩, ⟨6,9,true,(69039/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpmmm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-152731299167/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((741551499751/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-621218482267/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((12094779057/245117187500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42984235448379/62750000000000))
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

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨469, false, (20928365349/31500500000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (42984235448379/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨125, false, (26169394443/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (85385581097363/125500000000000)⟩, ⟨24, false, (84829487597363/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (4926874501581/31375000000000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (21029773006881/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (13031689159/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((13031689159/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20928365349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (527528311281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((527528311281/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (8825771/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((8825771/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (42984235448379/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42984235448379/62750000000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52765631203/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52765631203/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26169394443/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26169394443/31500500000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,9) true (10573857937/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10573857937/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (85385581097363/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((85385581097363/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (84829487597363/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((84829487597363/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (4926874501581/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-4926874501581/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (6861729/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-6861729/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21029773006881/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21029773006881/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 45, 36], ⟨349, true, (343031/1000000)⟩⟩, ⟨.polynomial 1, [84, 74, 81, 79, 29], ⟨13, true, (55269/500000)⟩⟩, ⟨.polynomial 2, [84, 62, 82, 66, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [68, 64, 67, 65, 19], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [87, 58, 2, 73, 30], ⟨123, true, (54411/500000)⟩⟩, ⟨.polynomial 5, [63, 55, 60, 59, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [63, 52, 5, 58, 12], ⟨346, true, (21191/200000)⟩⟩, ⟨.polynomial 7, [61, 53, 60, 59, 13], ⟨356, true, (132099/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (132099/1000000)⟩, ⟨346, true, (21191/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (54411/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (55269/500000)⟩, ⟨349, true, (343031/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 50, 63, 52, 18], ⟨148, true, (17707/125000)⟩⟩, ⟨.polynomial 9, [87, 53, 82, 67, 17], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 10, [88, 45, 82, 64, 32], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 11, [91, 65, 84, 6, 24], ⟨13, true, (28559/250000)⟩⟩, ⟨.polynomial 12, [9, 51, 83, 76, 35], ⟨129, true, (55617/500000)⟩⟩, ⟨.polynomial 13, [77, 43, 9, 49, 15], ⟨279, true, (115503/1000000)⟩⟩, ⟨.polynomial 14, [66, 75, 60, 77, 63, 76, 32], ⟨169, true, (110309/1000000)⟩⟩, ⟨.polynomial 15, [69, 94, 88, 83, 3, 77, 41], ⟨126, true, (721/6250)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (721/6250)⟩, ⟨169, true, (110309/1000000)⟩, ⟨279, true, (115503/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨13, true, (28559/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (17707/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 61, 51, 92, 88, 65, 23], ⟨17, true, (6461/62500)⟩⟩, ⟨.polynomial 17, [83, 63, 79, 16, 82, 70, 34], ⟨456, true, (27821/250000)⟩⟩, ⟨.polynomial 18, [99, 57, 91, 82, 98, 59, 31], ⟨49, true, (150903/500000)⟩⟩, ⟨.polynomial 19, [101, 53, 0, 81, 16, 1, 33], ⟨56, true, (6697/50000)⟩⟩, ⟨.polynomial 20, [102, 53, 84, 92, 17, 63, 43], ⟨257, true, (119271/1000000)⟩⟩, ⟨.polynomial 21, [79, 53, 65, 68, 75, 59, 30], ⟨568, true, (14543/125000)⟩⟩, ⟨.polynomial 22, [100, 53, 95, 67, 10, 55, 30], ⟨79, true, (24481/250000)⟩⟩, ⟨.polynomial 23, [100, 98, 16], ⟨34, true, (58391/200000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (58391/200000)⟩, ⟨79, true, (24481/250000)⟩, ⟨568, true, (14543/125000)⟩, ⟨257, true, (119271/1000000)⟩, ⟨56, true, (6697/50000)⟩, ⟨49, true, (150903/500000)⟩, ⟨456, true, (27821/250000)⟩, ⟨17, true, (6461/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 7, 59], ⟨15, true, (9043/31250)⟩⟩, ⟨.polynomial 25, [5, 95, 3], ⟨58, true, (85821/250000)⟩⟩, ⟨.polynomial 26, [98, 3, 59], ⟨59, true, (70981/250000)⟩⟩, ⟨.polynomial 27, [95, 89, 19], ⟨235, true, (318099/1000000)⟩⟩, ⟨.polynomial 28, [93, 90, 10], ⟨245, true, (74321/250000)⟩⟩, ⟨.polynomial 29, [8, 15, 62], ⟨259, true, (163887/500000)⟩⟩, ⟨.polynomial 30, [38, 22, 82], ⟨156, false, (162849/250000)⟩⟩, ⟨.polynomial 31, [20, 76, 64], ⟨359, true, (358429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (358429/1000000)⟩, ⟨156, false, (162849/250000)⟩, ⟨259, true, (163887/500000)⟩, ⟨245, true, (74321/250000)⟩, ⟨235, true, (318099/1000000)⟩, ⟨59, true, (70981/250000)⟩, ⟨58, true, (85821/250000)⟩, ⟨15, true, (9043/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 78, 17], ⟨139, true, (296309/1000000)⟩⟩, ⟨.polynomial 33, [107, 62], ⟨248, true, (47327/500000)⟩⟩, ⟨.polynomial 34, [9, 3], ⟨16, true, (21023/200000)⟩⟩, ⟨.polynomial 35, [8, 35], ⟨69, true, (24037/200000)⟩⟩, ⟨.polynomial 36, [73, 39], ⟨146, true, (16891/125000)⟩⟩, ⟨.polynomial 37, [5, 42], ⟨589, true, (116673/1000000)⟩⟩, ⟨.polynomial 38, [13], ⟨13, true, (9043/31250)⟩⟩, ⟨.polynomial 39, [83], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨589, true, (116673/1000000)⟩, ⟨146, true, (16891/125000)⟩, ⟨69, true, (24037/200000)⟩, ⟨16, true, (21023/200000)⟩, ⟨248, true, (47327/500000)⟩, ⟨139, true, (296309/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨589, true, (116673/1000000)⟩, ⟨146, true, (16891/125000)⟩, ⟨69, true, (24037/200000)⟩, ⟨16, true, (21023/200000)⟩, ⟨248, true, (47327/500000)⟩, ⟨139, true, (296309/1000000)⟩, ⟨359, true, (358429/1000000)⟩, ⟨259, true, (163887/500000)⟩, ⟨245, true, (74321/250000)⟩, ⟨235, true, (318099/1000000)⟩, ⟨58, true, (85821/250000)⟩, ⟨15, true, (9043/31250)⟩, ⟨34, true, (58391/200000)⟩, ⟨79, true, (24481/250000)⟩, ⟨257, true, (119271/1000000)⟩, ⟨56, true, (6697/50000)⟩, ⟨17, true, (6461/62500)⟩, ⟨126, true, (721/6250)⟩, ⟨129, true, (55617/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (17707/125000)⟩, ⟨356, true, (132099/1000000)⟩, ⟨346, true, (21191/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨139, false, (42984235448379/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 24, 27, 29, 30, 31, 32, 33, 34, 41, 43, 44, 46, 47, 48, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 97, 98, 99, 102, 104, 105, 107, 110, 111, 112, 114, 115, 117, 118, 120, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [66], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 26, 80, 81, 78, 22, 59], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 27, 81, 82, 20, 66, 57], ⟨167, true, (115263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [50, 28, 82, 83, 79, 10, 57], ⟨169, true, (27363/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 28, 21, 84, 82, 71, 61], ⟨468, true, (15129/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [49, 66, 9, 85, 17, 31, 7], ⟨568, true, (6957/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [48, 58, 24, 83, 52, 51], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [49, 59, 25, 84, 48, 46], ⟨78, false, (735583/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (6957/50000)⟩, ⟨468, true, (15129/125000)⟩, ⟨169, true, (27363/200000)⟩, ⟨167, true, (115263/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 60, 26, 85, 22, 77, 76], ⟨347, true, (191473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 61, 27, 86, 87, 66, 32], ⟨478, true, (25213/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 4, 85, 27, 95, 21, 84], ⟨236, true, (29221/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 62, 26, 88, 95, 21, 83], ⟨247, true, (340191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 62, 87, 17, 34, 71, 69], ⟨456, true, (26033/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [50, 0, 84, 86, 85, 22], ⟨269, true, (137717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [51, 1, 85, 87, 49, 70], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 18, 34, 88, 89, 82, 78], ⟨368, true, (22547/200000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (137717/1000000)⟩, ⟨456, true, (26033/200000)⟩, ⟨247, true, (340191/1000000)⟩, ⟨236, true, (29221/250000)⟩, ⟨478, true, (25213/200000)⟩, ⟨347, true, (191473/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [50, 66, 86, 35, 26, 75, 73], ⟨456, true, (136337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 67, 87, 36, 5, 72, 7], ⟨467, true, (62501/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 21, 83, 43, 103, 102, 100], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 70, 79, 40, 20, 32, 95], ⟨17, true, (141507/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 16, 81, 85, 86, 28], ⟨356, true, (71441/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 73, 76, 79, 105, 104, 103], ⟨27, true, (137081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 74, 77, 80, 36, 103, 23], ⟨37, true, (82381/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [8, 71, 76, 5, 95, 9], ⟨279, true, (123229/1000000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (123229/1000000)⟩, ⟨37, true, (82381/250000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨467, true, (62501/500000)⟩, ⟨456, true, (136337/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨279, true, (123229/1000000)⟩, ⟨37, true, (82381/250000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨17, true, (141507/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨467, true, (62501/500000)⟩, ⟨456, true, (136337/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (137717/1000000)⟩, ⟨236, true, (29221/250000)⟩, ⟨347, true, (191473/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (15129/125000)⟩, ⟨169, true, (27363/200000)⟩, ⟨167, true, (115263/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9043/31250)⟩, ⟨248, true, (47327/500000)⟩, ⟨257, true, (119271/1000000)⟩, ⟨129, true, (55617/500000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 40, 44, 45, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [5, 70, 65], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 42, [71, 68, 16], ⟨48, true, (38379/125000)⟩⟩, ⟨.polynomial 43, [71, 6, 49], ⟨15, true, (327507/1000000)⟩⟩, ⟨.polynomial 44, [14, 66, 6], ⟨235, true, (176383/500000)⟩⟩, ⟨.polynomial 45, [15, 14, 60], ⟨239, true, (347601/1000000)⟩⟩, ⟨.polynomial 46, [70, 68, 12], ⟨245, true, (322337/1000000)⟩⟩, ⟨.polynomial 47, [29, 6, 52], ⟨259, true, (671/2000)⟩⟩, ⟨.polynomial 0, [19, 62, 55], ⟨349, true, (377473/1000000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (377473/1000000)⟩, ⟨259, true, (671/2000)⟩, ⟨245, true, (322337/1000000)⟩, ⟨239, true, (347601/1000000)⟩, ⟨235, true, (176383/500000)⟩, ⟨15, true, (327507/1000000)⟩, ⟨48, true, (38379/125000)⟩, ⟨24, true, (302991/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [66, 65, 25], ⟨137, true, (301263/1000000)⟩⟩, ⟨.polynomial 49, [67, 17, 54], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 50, [68, 66, 26], ⟨139, true, (64563/200000)⟩⟩, ⟨.polynomial 51, [17, 59, 54], ⟨469, true, (155501/500000)⟩⟩, ⟨.polynomial 52, [30, 58, 55], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 2, [12, 37, 85, 77, 46], ⟨29, true, (14011/125000)⟩⟩, ⟨.polynomial 53, [80, 78, 9, 36, 45], ⟨234, true, (55587/500000)⟩⟩, ⟨.polynomial 3, [80, 8, 79, 78, 49], ⟨269, true, (69379/500000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (69379/500000)⟩, ⟨234, true, (55587/500000)⟩, ⟨29, true, (14011/125000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨469, true, (155501/500000)⟩, ⟨139, true, (64563/200000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (301263/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [87, 74, 37, 19, 46], ⟨36, true, (103373/1000000)⟩⟩, ⟨.polynomial 5, [79, 7, 77, 76, 37], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 55, [3, 70, 12, 78, 37], ⟨248, true, (131753/1000000)⟩⟩, ⟨.polynomial 8, [80, 71, 79, 73, 38], ⟨148, true, (217729/1000000)⟩⟩, ⟨.polynomial 56, [80, 71, 12, 72, 39], ⟨489, true, (71493/500000)⟩⟩, ⟨.polynomial 9, [92, 75, 18, 83, 51], ⟨45, true, (859/4000)⟩⟩, ⟨.polynomial 57, [81, 74, 4, 76, 48], ⟨345, true, (125447/1000000)⟩⟩, ⟨.polynomial 58, [44, 70, 20, 14, 53], ⟨17, true, (17909/125000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (17909/125000)⟩, ⟨345, true, (125447/1000000)⟩, ⟨45, true, (859/4000)⟩, ⟨489, true, (71493/500000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨248, true, (131753/1000000)⟩, ⟨358, true, (14069/100000)⟩, ⟨36, true, (103373/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [10, 73, 92, 88, 63], ⟨129, true, (1784/15625)⟩⟩, ⟨.polynomial 13, [89, 68, 9, 73, 34], ⟨279, true, (123383/1000000)⟩⟩, ⟨.polynomial 15, [85, 31, 23, 37, 47, 89, 67], ⟨126, true, (16701/100000)⟩⟩, ⟨.polynomial 59, [79, 38, 9, 92, 87, 90, 46], ⟨268, true, (106547/1000000)⟩⟩, ⟨.polynomial 60, [6, 86, 35, 49, 98, 87, 48], ⟨56, true, (5373/31250)⟩⟩, ⟨.polynomial 61, [10, 85, 8, 40, 93, 37, 60], ⟨346, true, (122309/1000000)⟩⟩, ⟨.polynomial 62, [89, 100, 27, 0, 51, 37, 71], ⟨146, true, (164349/1000000)⟩⟩, ⟨.polynomial 20, [30, 77, 95, 100, 17, 84, 70], ⟨257, true, (12291/100000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (12291/100000)⟩, ⟨146, true, (164349/1000000)⟩, ⟨346, true, (122309/1000000)⟩, ⟨56, true, (5373/31250)⟩, ⟨268, true, (106547/1000000)⟩, ⟨126, true, (16701/100000)⟩, ⟨279, true, (123383/1000000)⟩, ⟨129, true, (1784/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [9, 77, 86, 40, 91, 47, 52], ⟨568, true, (11019/62500)⟩⟩, ⟨.polynomial 63, [13, 89, 23, 21, 93, 49, 53], ⟨689, true, (17459/100000)⟩⟩, ⟨.polynomial 22, [105, 78, 31, 89, 55, 80, 64], ⟨79, true, (60827/500000)⟩⟩, ⟨.polynomial 23, [18, 105, 5], ⟨34, true, (159341/500000)⟩⟩, ⟨.polynomial 24, [105, 12, 83], ⟨15, true, (41159/125000)⟩⟩, ⟨.polynomial 29, [5, 11, 83], ⟨259, true, (339293/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (41159/125000)⟩⟩, ⟨.polynomial 40, [16], ⟨135, false, (874553/1000000)⟩⟩]
def state12 : List Endpoint := [⟨135, false, (874553/1000000)⟩, ⟨13, true, (41159/125000)⟩, ⟨259, true, (339293/1000000)⟩, ⟨15, true, (41159/125000)⟩, ⟨34, true, (159341/500000)⟩, ⟨79, true, (60827/500000)⟩, ⟨689, true, (17459/100000)⟩, ⟨568, true, (11019/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [82, 10, 110, 23, 3, 99, 94], ⟨156, true, (333147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 11, 111, 24, 17, 32, 91], ⟨167, true, (3097/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [84, 12, 112, 25, 110, 31, 91], ⟨169, true, (142133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 46, 14, 26, 41, 103, 95], ⟨468, true, (12789/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 91, 20, 113, 49, 107, 17], ⟨267, true, (106809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 92, 21, 114, 9, 22, 106], ⟨347, true, (196633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 93, 22, 115, 44, 98, 26], ⟨478, true, (28147/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 14, 114, 18, 120, 43, 113], ⟨236, true, (60281/500000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (60281/500000)⟩, ⟨478, true, (28147/200000)⟩, ⟨347, true, (196633/1000000)⟩, ⟨267, true, (106809/1000000)⟩, ⟨468, true, (12789/100000)⟩, ⟨169, true, (142133/1000000)⟩, ⟨167, true, (3097/25000)⟩, ⟨156, true, (333147/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (60281/500000)⟩, ⟨478, true, (28147/200000)⟩, ⟨347, true, (196633/1000000)⟩, ⟨267, true, (106809/1000000)⟩, ⟨468, true, (12789/100000)⟩, ⟨169, true, (142133/1000000)⟩, ⟨167, true, (3097/25000)⟩, ⟨156, true, (333147/1000000)⟩, ⟨135, false, (874553/1000000)⟩, ⟨13, true, (41159/125000)⟩, ⟨259, true, (339293/1000000)⟩, ⟨15, true, (41159/125000)⟩, ⟨34, true, (159341/500000)⟩, ⟨79, true, (60827/500000)⟩, ⟨689, true, (17459/100000)⟩, ⟨146, true, (164349/1000000)⟩, ⟨346, true, (122309/1000000)⟩, ⟨268, true, (106547/1000000)⟩, ⟨126, true, (16701/100000)⟩, ⟨129, true, (1784/15625)⟩, ⟨345, true, (125447/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨248, true, (131753/1000000)⟩, ⟨29, true, (14011/125000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (301263/1000000)⟩, ⟨245, true, (322337/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨37, true, (82381/250000)⟩, ⟨27, true, (137081/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨456, true, (136337/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 25, 28, 29, 34, 35, 38, 39, 42, 47, 49, 50, 51, 55, 57, 61, 62, 67, 68, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 57, 13, 79, 28, 27, 74], ⟨247, true, (180827/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 32, 74, 1, 31, 30, 80], ⟨67, true, (130577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 34, 75, 77, 76, 12], ⟨269, true, (139269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 18, 21, 78, 79, 74, 28], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [48, 60, 21, 22, 31, 69, 67], ⟨456, true, (142127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [49, 61, 22, 23, 4, 66, 6], ⟨467, true, (132349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 21, 75, 22, 89, 34, 88], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 14, 76, 38, 88, 16], ⟨36, true, (2753/25000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (2753/25000)⟩, ⟨26, true, (60043/500000)⟩, ⟨467, true, (132349/1000000)⟩, ⟨456, true, (142127/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (139269/1000000)⟩, ⟨67, true, (130577/1000000)⟩, ⟨247, true, (180827/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 66, 34, 46, 44, 45], ⟨347, false, (125343/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 66, 75, 47, 18, 20, 87], ⟨17, true, (75681/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 68, 71, 74, 22, 91, 19], ⟨37, true, (355309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 66, 70, 72, 15, 67, 25], ⟨678, true, (56767/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [45, 66, 71, 6, 40, 5, 35], ⟨27, true, (141557/1000000)⟩⟩, ⟨.polynomial 64, [41, 59], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 41, [7, 94, 89], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 42, [95, 92, 19], ⟨48, true, (31389/100000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (31389/100000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨27, true, (141557/1000000)⟩, ⟨678, true, (56767/500000)⟩, ⟨37, true, (355309/1000000)⟩, ⟨17, true, (75681/500000)⟩, ⟨347, false, (125343/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [95, 6, 74], ⟨15, true, (168681/500000)⟩⟩, ⟨.polynomial 65, [17, 20, 85], ⟨237, true, (320371/1000000)⟩⟩, ⟨.polynomial 45, [18, 15, 85], ⟨239, true, (352831/1000000)⟩⟩, ⟨.polynomial 46, [94, 92, 14], ⟨245, true, (328127/1000000)⟩⟩, ⟨.polynomial 0, [22, 86, 79], ⟨349, true, (382633/1000000)⟩⟩, ⟨.polynomial 48, [90, 89, 27], ⟨137, true, (7747/25000)⟩⟩, ⟨.polynomial 49, [91, 18, 78], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 50, [92, 90, 28], ⟨139, true, (328133/1000000)⟩⟩]
def state16 : List Endpoint := [⟨139, true, (328133/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (7747/25000)⟩, ⟨349, true, (382633/1000000)⟩, ⟨245, true, (328127/1000000)⟩, ⟨239, true, (352831/1000000)⟩, ⟨237, true, (320371/1000000)⟩, ⟨15, true, (168681/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [18, 83, 78], ⟨469, true, (318349/1000000)⟩⟩, ⟨.polynomial 2, [10, 44, 107, 99, 70], ⟨29, true, (28377/250000)⟩⟩, ⟨.polynomial 53, [102, 100, 7, 48, 69], ⟨234, true, (126673/1000000)⟩⟩, ⟨.polynomial 5, [47, 4, 98, 97, 64], ⟨358, true, (70929/500000)⟩⟩, ⟨.polynomial 55, [1, 91, 8, 99, 64], ⟨248, true, (138223/1000000)⟩⟩, ⟨.polynomial 56, [100, 91, 8, 92, 65], ⟨489, true, (28911/200000)⟩⟩, ⟨.polynomial 9, [111, 95, 13, 50, 38], ⟨45, true, (217367/1000000)⟩⟩, ⟨.polynomial 57, [101, 94, 3, 96, 70], ⟨345, true, (125841/1000000)⟩⟩]
def state17 : List Endpoint := [⟨345, true, (125841/1000000)⟩, ⟨45, true, (217367/1000000)⟩, ⟨489, true, (28911/200000)⟩, ⟨248, true, (138223/1000000)⟩, ⟨358, true, (70929/500000)⟩, ⟨234, true, (126673/1000000)⟩, ⟨29, true, (28377/250000)⟩, ⟨469, true, (318349/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨345, true, (125841/1000000)⟩, ⟨45, true, (217367/1000000)⟩, ⟨489, true, (28911/200000)⟩, ⟨248, true, (138223/1000000)⟩, ⟨358, true, (70929/500000)⟩, ⟨29, true, (28377/250000)⟩, ⟨469, true, (318349/1000000)⟩, ⟨139, true, (328133/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (7747/25000)⟩, ⟨245, true, (328127/1000000)⟩, ⟨237, true, (320371/1000000)⟩, ⟨15, true, (168681/500000)⟩, ⟨48, true, (31389/100000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨27, true, (141557/1000000)⟩, ⟨678, true, (56767/500000)⟩, ⟨37, true, (355309/1000000)⟩, ⟨347, false, (125343/250000)⟩, ⟨36, true, (2753/25000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (142127/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨67, true, (130577/1000000)⟩, ⟨247, true, (180827/500000)⟩, ⟨236, true, (60281/500000)⟩, ⟨169, true, (142133/1000000)⟩, ⟨135, false, (874553/1000000)⟩, ⟨13, true, (41159/125000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 31, 32, 37, 40, 41, 53, 56, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 58, [29, 56, 12, 9, 28], ⟨17, true, (19319/125000)⟩⟩, ⟨.polynomial 66, [12, 58, 26, 65, 20], ⟨279, true, (126509/1000000)⟩⟩, ⟨.polynomial 12, [7, 60, 78, 74, 50], ⟨129, true, (14331/125000)⟩⟩, ⟨.polynomial 15, [71, 24, 15, 29, 32, 74, 53], ⟨126, true, (22053/125000)⟩⟩, ⟨.polynomial 59, [65, 30, 8, 77, 73, 75, 39], ⟨268, true, (108019/1000000)⟩⟩, ⟨.polynomial 60, [6, 72, 27, 34, 83, 73, 41], ⟨56, true, (91231/500000)⟩⟩, ⟨.polynomial 61, [9, 71, 8, 32, 78, 29, 47], ⟨346, true, (12547/100000)⟩⟩, ⟨.polynomial 67, [36, 13, 14, 85, 83, 0, 56], ⟨146, true, (176883/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (176883/1000000)⟩, ⟨346, true, (12547/100000)⟩, ⟨56, true, (91231/500000)⟩, ⟨268, true, (108019/1000000)⟩, ⟨126, true, (22053/125000)⟩, ⟨129, true, (14331/125000)⟩, ⟨279, true, (126509/1000000)⟩, ⟨17, true, (19319/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [22, 63, 80, 85, 13, 70, 56], ⟨257, true, (12341/100000)⟩⟩, ⟨.polynomial 63, [39, 74, 17, 15, 78, 36, 45], ⟨689, true, (35849/200000)⟩⟩, ⟨.polynomial 22, [89, 63, 22, 74, 39, 65, 38], ⟨79, true, (25443/200000)⟩⟩, ⟨.polynomial 23, [31, 89, 4], ⟨34, true, (32859/100000)⟩⟩, ⟨.polynomial 24, [89, 11, 68], ⟨15, true, (42569/125000)⟩⟩, ⟨.polynomial 29, [4, 11, 68], ⟨259, true, (342919/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (42569/125000)⟩⟩, ⟨.polynomial 40, [15], ⟨135, false, (874159/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (874159/1000000)⟩, ⟨13, true, (42569/125000)⟩, ⟨259, true, (342919/1000000)⟩, ⟨15, true, (42569/125000)⟩, ⟨34, true, (32859/100000)⟩, ⟨79, true, (25443/200000)⟩, ⟨689, true, (35849/200000)⟩, ⟨257, true, (12341/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [67, 9, 94, 36, 15, 25, 75], ⟨167, true, (63377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [68, 10, 95, 37, 93, 24, 75], ⟨169, true, (577/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 50, 12, 38, 31, 87, 79], ⟨468, true, (8063/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 75, 18, 96, 40, 90, 15], ⟨267, true, (27143/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 76, 19, 97, 8, 20, 90], ⟨347, true, (24789/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 77, 20, 98, 6, 5], ⟨137, false, (289907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 78, 21, 99, 35, 83, 52], ⟨478, true, (141701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 78, 12, 100, 37, 33, 95], ⟨247, true, (72999/200000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (72999/200000)⟩, ⟨478, true, (141701/1000000)⟩, ⟨137, false, (289907/500000)⟩, ⟨347, true, (24789/125000)⟩, ⟨267, true, (27143/250000)⟩, ⟨468, true, (8063/62500)⟩, ⟨169, true, (577/4000)⟩, ⟨167, true, (63377/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [70, 79, 13, 101, 102, 46, 30], ⟨467, true, (134223/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 42, 100, 49, 106, 36, 99], ⟨236, true, (60873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 58, 97, 0, 42, 44, 103], ⟨67, true, (134611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 49, 98, 100, 99, 13], ⟨269, true, (69879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 20, 24, 101, 102, 97, 36], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [71, 83, 24, 25, 39, 92, 90], ⟨456, true, (143097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 22, 97, 23, 111, 44, 110], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 87, 40, 68, 16, 18], ⟨17, true, (19619/125000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (19619/125000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (143097/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨269, true, (69879/500000)⟩, ⟨67, true, (134611/1000000)⟩, ⟨236, true, (60873/500000)⟩, ⟨467, true, (134223/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (19619/125000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (143097/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨269, true, (69879/500000)⟩, ⟨67, true, (134611/1000000)⟩, ⟨236, true, (60873/500000)⟩, ⟨467, true, (134223/1000000)⟩, ⟨247, true, (72999/200000)⟩, ⟨478, true, (141701/1000000)⟩, ⟨137, false, (289907/500000)⟩, ⟨347, true, (24789/125000)⟩, ⟨267, true, (27143/250000)⟩, ⟨468, true, (8063/62500)⟩, ⟨169, true, (577/4000)⟩, ⟨167, true, (63377/500000)⟩, ⟨135, false, (874159/1000000)⟩, ⟨13, true, (42569/125000)⟩, ⟨259, true, (342919/1000000)⟩, ⟨34, true, (32859/100000)⟩, ⟨689, true, (35849/200000)⟩, ⟨129, true, (14331/125000)⟩, ⟨345, true, (125841/1000000)⟩, ⟨248, true, (138223/1000000)⟩, ⟨137, true, (7747/25000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 29, 32, 35, 41, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 53, 24, 34, 32, 33], ⟨347, false, (248591/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 54, 57, 60, 26, 27, 78], ⟨27, true, (144251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 55, 58, 61, 21, 78, 19], ⟨37, true, (181903/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 53, 57, 59, 16, 54, 23], ⟨678, true, (14319/125000)⟩⟩, ⟨.polynomial 64, [29, 45], ⟨25, true, (191899/1000000)⟩⟩, ⟨.polynomial 41, [6, 80, 75], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 42, [81, 78, 19], ⟨48, true, (4922/15625)⟩⟩, ⟨.polynomial 43, [81, 7, 60], ⟨15, true, (42869/125000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (42869/125000)⟩, ⟨48, true, (4922/15625)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨678, true, (14319/125000)⟩, ⟨37, true, (181903/500000)⟩, ⟨27, true, (144251/1000000)⟩, ⟨347, false, (248591/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [14, 76, 37], ⟨235, true, (89407/250000)⟩⟩, ⟨.polynomial 65, [15, 21, 72], ⟨237, true, (161659/500000)⟩⟩, ⟨.polynomial 45, [16, 14, 72], ⟨239, true, (44313/125000)⟩⟩, ⟨.polynomial 46, [81, 79, 13], ⟨245, true, (329097/1000000)⟩⟩, ⟨.polynomial 0, [23, 73, 66], ⟨349, true, (48039/125000)⟩⟩, ⟨.polynomial 48, [77, 76, 28], ⟨137, true, (156377/500000)⟩⟩, ⟨.polynomial 49, [78, 17, 65], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 50, [79, 77, 29], ⟨139, true, (1321/4000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (1321/4000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (156377/500000)⟩, ⟨349, true, (48039/125000)⟩, ⟨245, true, (329097/1000000)⟩, ⟨239, true, (44313/125000)⟩, ⟨237, true, (161659/500000)⟩, ⟨235, true, (89407/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [23, 70, 65], ⟨469, true, (320223/1000000)⟩⟩, ⟨.polynomial 2, [11, 38, 94, 86, 57], ⟨29, true, (4549/40000)⟩⟩, ⟨.polynomial 53, [89, 87, 7, 41, 56], ⟨234, true, (129541/1000000)⟩⟩, ⟨.polynomial 4, [97, 84, 36, 10, 66], ⟨123, true, (53147/250000)⟩⟩, ⟨.polynomial 68, [37, 83, 17, 84, 30], ⟨36, true, (7061/62500)⟩⟩, ⟨.polynomial 5, [43, 6, 87, 86, 54], ⟨358, true, (142061/1000000)⟩⟩, ⟨.polynomial 55, [3, 80, 10, 88, 54], ⟨248, true, (139389/1000000)⟩⟩, ⟨.polynomial 56, [89, 80, 10, 81, 55], ⟨489, true, (29013/200000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (29013/200000)⟩, ⟨248, true, (139389/1000000)⟩, ⟨358, true, (142061/1000000)⟩, ⟨36, true, (7061/62500)⟩, ⟨123, true, (53147/250000)⟩, ⟨234, true, (129541/1000000)⟩, ⟨29, true, (4549/40000)⟩, ⟨469, true, (320223/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 57, [89, 82, 2, 84, 59], ⟨345, true, (125909/1000000)⟩⟩, ⟨.polynomial 58, [42, 78, 17, 11, 41], ⟨17, true, (15893/100000)⟩⟩, ⟨.polynomial 66, [16, 80, 34, 87, 25], ⟨279, true, (128751/1000000)⟩⟩, ⟨.polynomial 12, [9, 82, 100, 96, 72], ⟨129, true, (717/6250)⟩⟩, ⟨.polynomial 15, [93, 29, 20, 34, 45, 96, 75], ⟨126, true, (179169/1000000)⟩⟩, ⟨.polynomial 59, [87, 35, 7, 99, 95, 97, 61], ⟨268, true, (108441/1000000)⟩⟩, ⟨.polynomial 69, [98, 14, 58, 10, 48, 94, 46], ⟨269, true, (141641/1000000)⟩⟩, ⟨.polynomial 61, [8, 93, 7, 37, 100, 34, 69], ⟨346, true, (25207/200000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (25207/200000)⟩, ⟨269, true, (141641/1000000)⟩, ⟨268, true, (108441/1000000)⟩, ⟨126, true, (179169/1000000)⟩, ⟨129, true, (717/6250)⟩, ⟨279, true, (128751/1000000)⟩, ⟨17, true, (15893/100000)⟩, ⟨345, true, (125909/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [49, 15, 16, 107, 105, 0, 78], ⟨146, true, (182271/1000000)⟩⟩, ⟨.polynomial 20, [27, 85, 102, 107, 15, 92, 78], ⟨257, true, (123479/1000000)⟩⟩, ⟨.polynomial 63, [61, 96, 19, 17, 100, 48, 67], ⟨689, true, (90199/500000)⟩⟩, ⟨.polynomial 22, [111, 85, 27, 96, 52, 87, 51], ⟨79, true, (129067/1000000)⟩⟩, ⟨.polynomial 23, [15, 111, 4], ⟨34, true, (332011/1000000)⟩⟩, ⟨.polynomial 24, [111, 11, 90], ⟨15, true, (34493/100000)⟩⟩, ⟨.polynomial 29, [4, 11, 90], ⟨259, true, (34523/100000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (34493/100000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (34493/100000)⟩, ⟨259, true, (34523/100000)⟩, ⟨15, true, (34493/100000)⟩, ⟨34, true, (332011/1000000)⟩, ⟨79, true, (129067/1000000)⟩, ⟨689, true, (90199/500000)⟩, ⟨257, true, (123479/1000000)⟩, ⟨146, true, (182271/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨13, true, (34493/100000)⟩, ⟨259, true, (34523/100000)⟩, ⟨15, true, (34493/100000)⟩, ⟨34, true, (332011/1000000)⟩, ⟨79, true, (129067/1000000)⟩, ⟨689, true, (90199/500000)⟩, ⟨146, true, (182271/1000000)⟩, ⟨346, true, (25207/200000)⟩, ⟨269, true, (141641/1000000)⟩, ⟨268, true, (108441/1000000)⟩, ⟨126, true, (179169/1000000)⟩, ⟨129, true, (717/6250)⟩, ⟨17, true, (15893/100000)⟩, ⟨345, true, (125909/1000000)⟩, ⟨248, true, (139389/1000000)⟩, ⟨36, true, (7061/62500)⟩, ⟨469, true, (320223/1000000)⟩, ⟨139, true, (1321/4000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (156377/500000)⟩, ⟨245, true, (329097/1000000)⟩, ⟨237, true, (161659/500000)⟩, ⟨48, true, (4922/15625)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨678, true, (14319/125000)⟩, ⟨37, true, (181903/500000)⟩, ⟨27, true, (144251/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (143097/1000000)⟩, ⟨67, true, (134611/1000000)⟩, ⟨478, true, (141701/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 23, 24, 25, 26, 28, 30, 33, 34, 35, 36, 37, 38, 41, 42, 45, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [13], ⟨135, false, (874091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 8, 81, 16, 13, 20, 62], ⟨167, true, (31947/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [55, 9, 82, 17, 80, 19, 62], ⟨169, true, (145131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 71, 33, 18, 25, 74, 34], ⟨468, true, (129193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 62, 16, 83, 32, 77, 14], ⟨267, true, (21803/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 63, 17, 84, 8, 18, 77], ⟨347, true, (198843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [55, 64, 18, 85, 6, 5], ⟨137, false, (144787/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 65, 19, 86, 29, 70, 39], ⟨478, true, (141859/1000000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (141859/1000000)⟩, ⟨137, false, (144787/250000)⟩, ⟨347, true, (198843/1000000)⟩, ⟨267, true, (21803/200000)⟩, ⟨468, true, (129193/1000000)⟩, ⟨169, true, (145131/1000000)⟩, ⟨167, true, (31947/250000)⟩, ⟨135, false, (874091/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 65, 12, 87, 31, 28, 82], ⟨247, true, (45689/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 66, 13, 88, 89, 38, 25], ⟨467, true, (26963/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [45, 35, 87, 40, 93, 31, 86], ⟨236, true, (122119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 45, 84, 0, 38, 37, 90], ⟨67, true, (136171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 18, 22, 87, 88, 83, 30], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [57, 69, 22, 23, 33, 78, 76], ⟨456, true, (71649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 20, 83, 21, 97, 37, 96], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 73, 34, 54, 15, 17], ⟨17, true, (40029/250000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (40029/250000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (71649/500000)⟩, ⟨368, true, (4603/40000)⟩, ⟨67, true, (136171/1000000)⟩, ⟨236, true, (122119/1000000)⟩, ⟨467, true, (26963/200000)⟩, ⟨247, true, (45689/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 74, 35, 55, 53, 54], ⟨347, false, (2479/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 75, 78, 81, 40, 41, 99], ⟨27, true, (72319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 76, 79, 82, 21, 99, 18], ⟨37, true, (18341/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 74, 78, 80, 15, 75, 24], ⟨678, true, (28697/250000)⟩⟩, ⟨.polynomial 64, [43, 66], ⟨25, true, (192149/1000000)⟩⟩, ⟨.polynomial 41, [6, 101, 96], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 42, [102, 99, 18], ⟨48, true, (315193/1000000)⟩⟩, ⟨.polynomial 43, [102, 7, 81], ⟨15, true, (86529/250000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (86529/250000)⟩, ⟨48, true, (315193/1000000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨678, true, (28697/250000)⟩, ⟨37, true, (18341/50000)⟩, ⟨27, true, (72319/500000)⟩, ⟨347, false, (2479/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [13, 97, 58], ⟨235, true, (358001/1000000)⟩⟩, ⟨.polynomial 65, [14, 20, 93], ⟨237, true, (162067/500000)⟩⟩, ⟨.polynomial 45, [15, 34, 93], ⟨239, true, (8919/25000)⟩⟩, ⟨.polynomial 46, [102, 100, 13], ⟨245, true, (164649/500000)⟩⟩, ⟨.polynomial 0, [22, 94, 87], ⟨349, true, (384843/1000000)⟩⟩, ⟨.polynomial 48, [98, 97, 27], ⟨137, true, (78447/250000)⟩⟩, ⟨.polynomial 49, [99, 17, 86], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 50, [100, 98, 28], ⟨139, true, (331131/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (331131/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (78447/250000)⟩, ⟨349, true, (384843/1000000)⟩, ⟨245, true, (164649/500000)⟩, ⟨239, true, (8919/25000)⟩, ⟨237, true, (162067/500000)⟩, ⟨235, true, (358001/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨139, true, (331131/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (78447/250000)⟩, ⟨349, true, (384843/1000000)⟩, ⟨245, true, (164649/500000)⟩, ⟨239, true, (8919/25000)⟩, ⟨237, true, (162067/500000)⟩, ⟨235, true, (358001/1000000)⟩, ⟨15, true, (86529/250000)⟩, ⟨48, true, (315193/1000000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨678, true, (28697/250000)⟩, ⟨37, true, (18341/50000)⟩, ⟨27, true, (72319/500000)⟩, ⟨347, false, (2479/5000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (71649/500000)⟩, ⟨368, true, (4603/40000)⟩, ⟨67, true, (136171/1000000)⟩, ⟨236, true, (122119/1000000)⟩, ⟨467, true, (26963/200000)⟩, ⟨247, true, (45689/125000)⟩, ⟨478, true, (141859/1000000)⟩, ⟨137, false, (144787/250000)⟩, ⟨169, true, (145131/1000000)⟩, ⟨135, false, (874091/1000000)⟩, ⟨13, true, (34493/100000)⟩, ⟨259, true, (34523/100000)⟩, ⟨129, true, (717/6250)⟩, ⟨345, true, (125909/1000000)⟩, ⟨248, true, (139389/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 43, 45, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [21, 59, 54], ⟨469, true, (64163/200000)⟩⟩, ⟨.polynomial 2, [11, 30, 83, 75, 46], ⟨29, true, (113757/1000000)⟩⟩, ⟨.polynomial 53, [78, 76, 7, 33, 45], ⟨234, true, (32593/250000)⟩⟩, ⟨.polynomial 4, [86, 73, 30, 10, 55], ⟨123, true, (107261/500000)⟩⟩, ⟨.polynomial 68, [31, 72, 17, 73, 28], ⟨36, true, (114293/1000000)⟩⟩, ⟨.polynomial 5, [35, 6, 76, 75, 43], ⟨358, true, (71047/500000)⟩⟩, ⟨.polynomial 55, [3, 69, 10, 77, 43], ⟨248, true, (139703/1000000)⟩⟩, ⟨.polynomial 56, [78, 69, 10, 70, 44], ⟨489, true, (72613/500000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (72613/500000)⟩, ⟨248, true, (139703/1000000)⟩, ⟨358, true, (71047/500000)⟩, ⟨36, true, (114293/1000000)⟩, ⟨123, true, (107261/500000)⟩, ⟨234, true, (32593/250000)⟩, ⟨29, true, (113757/1000000)⟩, ⟨469, true, (64163/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [78, 71, 2, 73, 48], ⟨345, true, (787/6250)⟩⟩, ⟨.polynomial 58, [36, 67, 17, 11, 35], ⟨17, true, (3219/20000)⟩⟩, ⟨.polynomial 66, [16, 69, 32, 76, 25], ⟨279, true, (1617/12500)⟩⟩, ⟨.polynomial 12, [9, 71, 89, 85, 61], ⟨129, true, (114731/1000000)⟩⟩, ⟨.polynomial 15, [82, 28, 20, 32, 39, 85, 64], ⟨126, true, (180261/1000000)⟩⟩, ⟨.polynomial 59, [76, 33, 7, 88, 84, 86, 50], ⟨268, true, (27141/250000)⟩⟩, ⟨.polynomial 69, [87, 14, 47, 10, 42, 83, 40], ⟨269, true, (142629/1000000)⟩⟩, ⟨.polynomial 61, [8, 82, 7, 35, 89, 33, 58], ⟨346, true, (31543/250000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (31543/250000)⟩, ⟨269, true, (142629/1000000)⟩, ⟨268, true, (27141/250000)⟩, ⟨126, true, (180261/1000000)⟩, ⟨129, true, (114731/1000000)⟩, ⟨279, true, (1617/12500)⟩, ⟨17, true, (3219/20000)⟩, ⟨345, true, (787/6250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [43, 15, 16, 96, 94, 0, 67], ⟨146, true, (92159/500000)⟩⟩, ⟨.polynomial 20, [27, 74, 91, 96, 15, 81, 67], ⟨257, true, (3859/31250)⟩⟩, ⟨.polynomial 63, [50, 85, 19, 17, 89, 43, 56], ⟨689, true, (18077/100000)⟩⟩, ⟨.polynomial 22, [100, 74, 27, 85, 46, 76, 45], ⟨79, true, (129879/1000000)⟩⟩, ⟨.polynomial 23, [15, 100, 4], ⟨34, true, (66693/200000)⟩⟩, ⟨.polynomial 24, [100, 11, 79], ⟨15, true, (6939/20000)⟩⟩, ⟨.polynomial 29, [4, 11, 79], ⟨259, true, (43231/125000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (6939/20000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (6939/20000)⟩, ⟨259, true, (43231/125000)⟩, ⟨15, true, (6939/20000)⟩, ⟨34, true, (66693/200000)⟩, ⟨79, true, (129879/1000000)⟩, ⟨689, true, (18077/100000)⟩, ⟨257, true, (3859/31250)⟩, ⟨146, true, (92159/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [15], ⟨135, false, (5463/6250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [78, 9, 105, 20, 15, 27, 86], ⟨167, true, (4007/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [79, 10, 106, 21, 104, 26, 86], ⟨169, true, (145527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 95, 46, 22, 36, 98, 50], ⟨468, true, (12933/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 86, 18, 107, 44, 101, 15], ⟨267, true, (13647/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 87, 19, 108, 8, 20, 101], ⟨347, true, (12441/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [79, 88, 20, 109, 6, 5], ⟨137, false, (72357/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [80, 89, 21, 110, 40, 94, 63], ⟨478, true, (28377/200000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (28377/200000)⟩, ⟨137, false, (72357/125000)⟩, ⟨347, true, (12441/62500)⟩, ⟨267, true, (13647/125000)⟩, ⟨468, true, (12933/100000)⟩, ⟨169, true, (145527/1000000)⟩, ⟨167, true, (4007/31250)⟩, ⟨135, false, (5463/6250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 89, 12, 111, 42, 36, 106], ⟨247, true, (365613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 90, 13, 112, 113, 50, 32], ⟨467, true, (134999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [69, 46, 111, 53, 117, 40, 110], ⟨236, true, (61111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 69, 108, 0, 49, 48, 114], ⟨67, true, (136617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 19, 23, 111, 112, 107, 37], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [81, 93, 23, 24, 41, 102, 100], ⟨456, true, (35837/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [76, 21, 107, 22, 121, 48, 120], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 97, 41, 78, 15, 17], ⟨17, true, (161467/1000000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (161467/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (35837/250000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136617/1000000)⟩, ⟨236, true, (61111/500000)⟩, ⟨467, true, (134999/1000000)⟩, ⟨247, true, (365613/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨17, true, (161467/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (35837/250000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136617/1000000)⟩, ⟨236, true, (61111/500000)⟩, ⟨467, true, (134999/1000000)⟩, ⟨247, true, (365613/1000000)⟩, ⟨478, true, (28377/200000)⟩, ⟨137, false, (72357/125000)⟩, ⟨347, true, (12441/62500)⟩, ⟨267, true, (13647/125000)⟩, ⟨468, true, (12933/100000)⟩, ⟨169, true, (145527/1000000)⟩, ⟨167, true, (4007/31250)⟩, ⟨135, false, (5463/6250)⟩, ⟨13, true, (6939/20000)⟩, ⟨259, true, (43231/125000)⟩, ⟨34, true, (66693/200000)⟩, ⟨689, true, (18077/100000)⟩, ⟨269, true, (142629/1000000)⟩, ⟨129, true, (114731/1000000)⟩, ⟨345, true, (787/6250)⟩, ⟨248, true, (139703/1000000)⟩, ⟨137, true, (78447/250000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (13031689159/15750250000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10573857937/12600200000)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 28, 31, 33, 42, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 53, 24, 34, 32, 33], ⟨347, false, (247653/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 54, 57, 60, 26, 27, 78], ⟨27, true, (9043/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 55, 58, 61, 20, 78, 18], ⟨37, true, (368127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 53, 57, 59, 15, 54, 22], ⟨678, true, (57439/500000)⟩⟩, ⟨.polynomial 64, [29, 45], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 41, [6, 80, 75], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 42, [81, 78, 18], ⟨48, true, (31533/100000)⟩⟩, ⟨.polynomial 43, [81, 7, 60], ⟨15, true, (347467/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (347467/1000000)⟩, ⟨48, true, (31533/100000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨678, true, (57439/500000)⟩, ⟨37, true, (368127/1000000)⟩, ⟨27, true, (9043/62500)⟩, ⟨347, false, (247653/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [13, 76, 37], ⟨235, true, (44763/125000)⟩⟩, ⟨.polynomial 65, [14, 20, 72], ⟨237, true, (162199/500000)⟩⟩, ⟨.polynomial 45, [15, 30, 72], ⟨239, true, (357851/1000000)⟩⟩, ⟨.polynomial 46, [81, 79, 13], ⟨245, true, (82337/250000)⟩⟩, ⟨.polynomial 0, [22, 73, 66], ⟨349, true, (12033/31250)⟩⟩, ⟨.polynomial 48, [77, 76, 27], ⟨137, true, (19639/62500)⟩⟩, ⟨.polynomial 49, [78, 17, 65], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 50, [79, 77, 28], ⟨139, true, (331527/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (331527/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨137, true, (19639/62500)⟩, ⟨349, true, (12033/31250)⟩, ⟨245, true, (82337/250000)⟩, ⟨239, true, (357851/1000000)⟩, ⟨237, true, (162199/500000)⟩, ⟨235, true, (44763/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [22, 70, 65], ⟨469, true, (320999/1000000)⟩⟩, ⟨.polynomial 2, [11, 38, 94, 86, 57], ⟨29, true, (56881/500000)⟩⟩, ⟨.polynomial 53, [89, 87, 7, 41, 56], ⟨234, true, (130673/1000000)⟩⟩, ⟨.polynomial 4, [97, 84, 35, 10, 66], ⟨123, true, (215387/1000000)⟩⟩, ⟨.polynomial 68, [36, 83, 17, 84, 29], ⟨36, true, (22977/200000)⟩⟩, ⟨.polynomial 5, [43, 6, 87, 86, 54], ⟨358, true, (142099/1000000)⟩⟩, ⟨.polynomial 55, [3, 80, 10, 88, 54], ⟨248, true, (13981/100000)⟩⟩, ⟨.polynomial 56, [89, 80, 10, 81, 55], ⟨489, true, (145291/1000000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (145291/1000000)⟩, ⟨248, true, (13981/100000)⟩, ⟨358, true, (142099/1000000)⟩, ⟨36, true, (22977/200000)⟩, ⟨123, true, (215387/1000000)⟩, ⟨234, true, (130673/1000000)⟩, ⟨29, true, (56881/500000)⟩, ⟨469, true, (320999/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [89, 82, 2, 84, 59], ⟨345, true, (62961/500000)⟩⟩, ⟨.polynomial 58, [41, 78, 17, 11, 40], ⟨17, true, (6473/40000)⟩⟩, ⟨.polynomial 66, [16, 80, 33, 87, 25], ⟨279, true, (64779/500000)⟩⟩, ⟨.polynomial 15, [92, 28, 19, 32, 43, 95, 74], ⟨126, true, (18071/100000)⟩⟩, ⟨.polynomial 59, [86, 33, 6, 98, 94, 96, 60], ⟨268, true, (108597/1000000)⟩⟩, ⟨.polynomial 69, [97, 13, 57, 9, 46, 93, 44], ⟨269, true, (143023/1000000)⟩⟩, ⟨.polynomial 61, [7, 92, 6, 35, 99, 33, 68], ⟨346, true, (126211/1000000)⟩⟩, ⟨.polynomial 67, [47, 14, 15, 106, 104, 0, 77], ⟨146, true, (185223/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (185223/1000000)⟩, ⟨346, true, (126211/1000000)⟩, ⟨269, true, (143023/1000000)⟩, ⟨268, true, (108597/1000000)⟩, ⟨126, true, (18071/100000)⟩, ⟨279, true, (64779/500000)⟩, ⟨17, true, (6473/40000)⟩, ⟨345, true, (62961/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 20, [26, 84, 101, 106, 14, 91, 77], ⟨257, true, (123489/1000000)⟩⟩, ⟨.polynomial 63, [60, 95, 18, 16, 99, 46, 66], ⟨689, true, (180899/1000000)⟩⟩, ⟨.polynomial 22, [110, 84, 26, 95, 50, 86, 49], ⟨79, true, (407/3125)⟩⟩, ⟨.polynomial 23, [14, 110, 4], ⟨34, true, (20881/62500)⟩⟩, ⟨.polynomial 24, [110, 10, 89], ⟨15, true, (13913/40000)⟩⟩, ⟨.polynomial 29, [4, 10, 89], ⟨259, true, (346047/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (13913/40000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (437039/500000)⟩⟩]
def state40 : List Endpoint := [⟨135, false, (437039/500000)⟩, ⟨13, true, (13913/40000)⟩, ⟨259, true, (346047/1000000)⟩, ⟨15, true, (13913/40000)⟩, ⟨34, true, (20881/62500)⟩, ⟨79, true, (407/3125)⟩, ⟨689, true, (180899/1000000)⟩, ⟨257, true, (123489/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨135, false, (437039/500000)⟩, ⟨13, true, (13913/40000)⟩, ⟨259, true, (346047/1000000)⟩, ⟨15, true, (13913/40000)⟩, ⟨34, true, (20881/62500)⟩, ⟨79, true, (407/3125)⟩, ⟨689, true, (180899/1000000)⟩, ⟨257, true, (123489/1000000)⟩, ⟨146, true, (185223/1000000)⟩, ⟨346, true, (126211/1000000)⟩, ⟨269, true, (143023/1000000)⟩, ⟨268, true, (108597/1000000)⟩, ⟨126, true, (18071/100000)⟩, ⟨17, true, (6473/40000)⟩, ⟨345, true, (62961/500000)⟩, ⟨248, true, (13981/100000)⟩, ⟨36, true, (22977/200000)⟩, ⟨469, true, (320999/1000000)⟩, ⟨139, true, (331527/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨137, true, (19639/62500)⟩, ⟨245, true, (82337/250000)⟩, ⟨237, true, (162199/500000)⟩, ⟨48, true, (31533/100000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨678, true, (57439/500000)⟩, ⟨37, true, (368127/1000000)⟩, ⟨27, true, (9043/62500)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (35837/250000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨67, true, (136617/1000000)⟩, ⟨478, true, (28377/200000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 23, 24, 25, 26, 28, 30, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 48, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [51, 9, 78, 16, 13, 20, 59], ⟨167, true, (128409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [52, 10, 79, 17, 77, 19, 59], ⟨169, true, (18213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 68, 34, 18, 25, 71, 35], ⟨468, true, (8087/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 59, 16, 80, 32, 74, 15], ⟨267, true, (2731/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 60, 17, 81, 8, 18, 74], ⟨347, true, (199147/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [54, 61, 18, 82, 6, 5], ⟨137, false, (578731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 62, 19, 83, 29, 67, 40], ⟨478, true, (8869/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 62, 12, 84, 31, 28, 79], ⟨247, true, (9141/25000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (9141/25000)⟩, ⟨478, true, (8869/62500)⟩, ⟨137, false, (578731/1000000)⟩, ⟨347, true, (199147/1000000)⟩, ⟨267, true, (2731/25000)⟩, ⟨468, true, (8087/62500)⟩, ⟨169, true, (18213/125000)⟩, ⟨167, true, (128409/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 63, 13, 85, 86, 38, 25], ⟨467, true, (135063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 35, 84, 41, 90, 31, 83], ⟨236, true, (24451/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [57, 46, 81, 0, 38, 37, 87], ⟨67, true, (34197/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [56, 65, 22, 23, 32, 74, 72], ⟨456, true, (143361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 20, 79, 21, 93, 36, 92], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 69, 33, 54, 14, 16], ⟨17, true, (2532/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 70, 34, 55, 53, 54], ⟨347, false, (495099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 71, 74, 77, 39, 40, 95], ⟨27, true, (72347/500000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (72347/500000)⟩, ⟨347, false, (495099/1000000)⟩, ⟨17, true, (2532/15625)⟩, ⟨26, true, (3767/31250)⟩, ⟨456, true, (143361/1000000)⟩, ⟨67, true, (34197/250000)⟩, ⟨236, true, (24451/200000)⟩, ⟨467, true, (135063/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 72, 75, 78, 20, 95, 17], ⟨37, true, (184347/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 70, 74, 76, 14, 71, 23], ⟨678, true, (114911/1000000)⟩⟩, ⟨.polynomial 64, [42, 64], ⟨25, true, (96093/500000)⟩⟩, ⟨.polynomial 41, [6, 97, 92], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 42, [98, 95, 17], ⟨48, true, (4928/15625)⟩⟩, ⟨.polynomial 43, [98, 7, 77], ⟨15, true, (21753/62500)⟩⟩, ⟨.polynomial 44, [12, 93, 58], ⟨235, true, (358137/1000000)⟩⟩, ⟨.polynomial 65, [13, 19, 89], ⟨237, true, (64899/200000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (64899/200000)⟩, ⟨235, true, (358137/1000000)⟩, ⟨15, true, (21753/62500)⟩, ⟨48, true, (4928/15625)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨678, true, (114911/1000000)⟩, ⟨37, true, (184347/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [14, 34, 89], ⟨239, true, (179139/500000)⟩⟩, ⟨.polynomial 46, [98, 96, 13], ⟨245, true, (329361/1000000)⟩⟩, ⟨.polynomial 0, [21, 90, 83], ⟨349, true, (385147/1000000)⟩⟩, ⟨.polynomial 48, [94, 93, 26], ⟨137, true, (314409/1000000)⟩⟩, ⟨.polynomial 50, [95, 93, 26], ⟨139, true, (41463/125000)⟩⟩, ⟨.polynomial 51, [20, 86, 81], ⟨469, true, (321063/1000000)⟩⟩, ⟨.polynomial 53, [104, 102, 5, 45, 74], ⟨234, true, (26157/200000)⟩⟩, ⟨.polynomial 4, [112, 99, 32, 8, 81], ⟨123, true, (107879/500000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (107879/500000)⟩, ⟨234, true, (26157/200000)⟩, ⟨469, true, (321063/1000000)⟩, ⟨139, true, (41463/125000)⟩, ⟨137, true, (314409/1000000)⟩, ⟨349, true, (385147/1000000)⟩, ⟨245, true, (329361/1000000)⟩, ⟨239, true, (179139/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨123, true, (107879/500000)⟩, ⟨234, true, (26157/200000)⟩, ⟨469, true, (321063/1000000)⟩, ⟨139, true, (41463/125000)⟩, ⟨137, true, (314409/1000000)⟩, ⟨349, true, (385147/1000000)⟩, ⟨245, true, (329361/1000000)⟩, ⟨237, true, (64899/200000)⟩, ⟨15, true, (21753/62500)⟩, ⟨48, true, (4928/15625)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨678, true, (114911/1000000)⟩, ⟨37, true, (184347/500000)⟩, ⟨27, true, (72347/500000)⟩, ⟨347, false, (495099/1000000)⟩, ⟨26, true, (3767/31250)⟩, ⟨456, true, (143361/1000000)⟩, ⟨67, true, (34197/250000)⟩, ⟨236, true, (24451/200000)⟩, ⟨247, true, (9141/25000)⟩, ⟨478, true, (8869/62500)⟩, ⟨137, false, (578731/1000000)⟩, ⟨169, true, (18213/125000)⟩, ⟨135, false, (437039/500000)⟩, ⟨13, true, (13913/40000)⟩, ⟨259, true, (346047/1000000)⟩, ⟨257, true, (123489/1000000)⟩, ⟨345, true, (62961/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 30, 32, 33, 34, 39, 46, 51, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [25, 62, 13, 63, 22], ⟨36, true, (57571/500000)⟩⟩, ⟨.polynomial 5, [29, 30, 66, 65, 38], ⟨358, true, (1421/10000)⟩⟩, ⟨.polynomial 55, [3, 59, 8, 67, 38], ⟨248, true, (17481/125000)⟩⟩, ⟨.polynomial 56, [68, 59, 8, 60, 39], ⟨489, true, (145319/1000000)⟩⟩, ⟨.polynomial 58, [29, 56, 12, 8, 28], ⟨17, true, (162201/1000000)⟩⟩, ⟨.polynomial 66, [12, 58, 25, 65, 20], ⟨279, true, (25927/200000)⟩⟩, ⟨.polynomial 15, [70, 22, 14, 25, 31, 73, 52], ⟨126, true, (180897/1000000)⟩⟩, ⟨.polynomial 59, [64, 26, 5, 76, 72, 74, 43], ⟨268, true, (108607/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (108607/1000000)⟩, ⟨126, true, (180897/1000000)⟩, ⟨279, true, (25927/200000)⟩, ⟨17, true, (162201/1000000)⟩, ⟨489, true, (145319/1000000)⟩, ⟨248, true, (17481/125000)⟩, ⟨358, true, (1421/10000)⟩, ⟨36, true, (57571/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [75, 11, 40, 8, 34, 71, 32], ⟨269, true, (71593/500000)⟩⟩, ⟨.polynomial 61, [6, 70, 5, 28, 77, 39, 50], ⟨346, true, (7889/62500)⟩⟩, ⟨.polynomial 63, [41, 71, 39, 12, 75, 33, 47], ⟨689, true, (45237/250000)⟩⟩, ⟨.polynomial 22, [86, 60, 19, 71, 36, 62, 35], ⟨79, true, (26079/200000)⟩⟩, ⟨.polynomial 23, [11, 86, 2], ⟨34, true, (167183/500000)⟩⟩, ⟨.polynomial 24, [86, 8, 65], ⟨15, true, (348201/1000000)⟩⟩, ⟨.polynomial 29, [41, 8, 65], ⟨259, true, (86531/250000)⟩⟩, ⟨.polynomial 38, [1], ⟨13, true, (348201/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (348201/1000000)⟩, ⟨259, true, (86531/250000)⟩, ⟨15, true, (348201/1000000)⟩, ⟨34, true, (167183/500000)⟩, ⟨79, true, (26079/200000)⟩, ⟨689, true, (45237/250000)⟩, ⟨346, true, (7889/62500)⟩, ⟨269, true, (71593/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 6, 90, 15, 11, 20, 71], ⟨167, true, (128489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [64, 7, 91, 16, 89, 20, 71], ⟨169, true, (72891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 80, 36, 17, 27, 83, 39], ⟨468, true, (6471/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 71, 14, 92, 35, 86, 12], ⟨267, true, (54633/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 72, 15, 93, 7, 48, 86], ⟨347, true, (39837/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 73, 16, 94, 5, 45], ⟨137, false, (289339/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 74, 17, 95, 31, 79, 53], ⟨478, true, (141913/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 74, 11, 96, 97, 40, 25], ⟨467, true, (67543/500000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (67543/500000)⟩, ⟨478, true, (141913/1000000)⟩, ⟨137, false, (289339/500000)⟩, ⟨347, true, (39837/200000)⟩, ⟨267, true, (54633/500000)⟩, ⟨468, true, (6471/50000)⟩, ⟨169, true, (72891/500000)⟩, ⟨167, true, (128489/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 36, 95, 42, 101, 31, 94], ⟨236, true, (122267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [68, 58, 92, 0, 39, 38, 98], ⟨67, true, (136859/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [68, 76, 18, 19, 32, 85, 83], ⟨456, true, (35841/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 79, 31, 65, 11, 13], ⟨17, true, (20287/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [68, 80, 83, 86, 38, 39, 104], ⟨27, true, (28939/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 81, 84, 87, 16, 104, 13], ⟨37, true, (368937/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 79, 83, 85, 11, 80, 19], ⟨678, true, (4597/40000)⟩⟩, ⟨.polynomial 42, [105, 102, 12], ⟨48, true, (15771/50000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (15771/50000)⟩, ⟨678, true, (4597/40000)⟩, ⟨37, true, (368937/1000000)⟩, ⟨27, true, (28939/200000)⟩, ⟨17, true, (20287/125000)⟩, ⟨456, true, (35841/250000)⟩, ⟨67, true, (136859/1000000)⟩, ⟨236, true, (122267/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨48, true, (15771/50000)⟩, ⟨678, true, (4597/40000)⟩, ⟨37, true, (368937/1000000)⟩, ⟨27, true, (28939/200000)⟩, ⟨17, true, (20287/125000)⟩, ⟨456, true, (35841/250000)⟩, ⟨67, true, (136859/1000000)⟩, ⟨236, true, (122267/1000000)⟩, ⟨467, true, (67543/500000)⟩, ⟨478, true, (141913/1000000)⟩, ⟨137, false, (289339/500000)⟩, ⟨347, true, (39837/200000)⟩, ⟨267, true, (54633/500000)⟩, ⟨169, true, (72891/500000)⟩, ⟨167, true, (128489/1000000)⟩, ⟨13, true, (348201/1000000)⟩, ⟨259, true, (86531/250000)⟩, ⟨269, true, (71593/500000)⟩, ⟨248, true, (17481/125000)⟩, ⟨358, true, (1421/10000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (437039/500000)⟩, ⟨345, true, (62961/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨148, true, (217729/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨356, true, (71441/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52765631203/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6861729/15687500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 23, 29, 30, 42, 48, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [67, 4, 47], ⟨15, true, (43537/125000)⟩⟩, ⟨.polynomial 44, [8, 63, 29], ⟨235, true, (358149/1000000)⟩⟩, ⟨.polynomial 65, [9, 14, 59], ⟨237, true, (324533/1000000)⟩⟩, ⟨.polynomial 45, [10, 20, 59], ⟨239, true, (358453/1000000)⟩⟩, ⟨.polynomial 46, [68, 66, 9], ⟨245, true, (82341/250000)⟩⟩, ⟨.polynomial 0, [16, 60, 53], ⟨349, true, (77037/200000)⟩⟩, ⟨.polynomial 48, [64, 63, 20], ⟨137, true, (314489/1000000)⟩⟩, ⟨.polynomial 50, [65, 63, 20], ⟨139, true, (165891/500000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (165891/500000)⟩, ⟨137, true, (314489/1000000)⟩, ⟨349, true, (77037/200000)⟩, ⟨245, true, (82341/250000)⟩, ⟨239, true, (358453/1000000)⟩, ⟨237, true, (324533/1000000)⟩, ⟨235, true, (358149/1000000)⟩, ⟨15, true, (43537/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 51, [16, 56, 51], ⟨469, true, (160543/500000)⟩⟩, ⟨.polynomial 53, [74, 72, 5, 27, 45], ⟨234, true, (130829/1000000)⟩⟩, ⟨.polynomial 4, [80, 69, 25, 8, 51], ⟨123, true, (53979/250000)⟩⟩, ⟨.polynomial 68, [26, 68, 13, 69, 21], ⟨36, true, (28813/250000)⟩⟩, ⟨.polynomial 55, [2, 64, 7, 72, 43], ⟨248, true, (69931/500000)⟩⟩, ⟨.polynomial 56, [73, 64, 7, 65, 44], ⟨489, true, (14533/100000)⟩⟩, ⟨.polynomial 58, [29, 61, 13, 7, 36], ⟨17, true, (162363/1000000)⟩⟩, ⟨.polynomial 15, [74, 36, 14, 22, 30, 77, 56], ⟨126, true, (180977/1000000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (180977/1000000)⟩, ⟨17, true, (162363/1000000)⟩, ⟨489, true, (14533/100000)⟩, ⟨248, true, (69931/500000)⟩, ⟨36, true, (28813/250000)⟩, ⟨123, true, (53979/250000)⟩, ⟨234, true, (130829/1000000)⟩, ⟨469, true, (160543/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [68, 23, 35, 80, 76, 78, 47], ⟨268, true, (108611/1000000)⟩⟩, ⟨.polynomial 69, [79, 9, 44, 6, 33, 75, 39], ⟨269, true, (71627/500000)⟩⟩, ⟨.polynomial 61, [5, 74, 4, 25, 81, 43, 54], ⟨346, true, (126229/1000000)⟩⟩, ⟨.polynomial 63, [45, 75, 43, 10, 79, 32, 51], ⟨689, true, (22621/125000)⟩⟩, ⟨.polynomial 23, [8, 88, 1], ⟨34, true, (334481/1000000)⟩⟩, ⟨.polynomial 24, [88, 6, 68], ⟨15, true, (348363/1000000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (348363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 4, 91, 11, 8, 16, 73], ⟨167, true, (128523/1000000)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (128523/1000000)⟩, ⟨13, true, (348363/1000000)⟩, ⟨15, true, (348363/1000000)⟩, ⟨34, true, (334481/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨346, true, (126229/1000000)⟩, ⟨269, true, (71627/500000)⟩, ⟨268, true, (108611/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 81, 30, 12, 24, 84, 33], ⟨468, true, (129433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 72, 10, 92, 46, 87, 9], ⟨267, true, (54639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 73, 11, 93, 5, 49, 87], ⟨347, true, (199201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [67, 74, 12, 94, 4, 49], ⟨137, false, (115731/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 29, 94, 34, 98, 25, 93], ⟨236, true, (3821/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 57, 91, 0, 32, 31, 96], ⟨67, true, (136889/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [67, 75, 13, 14, 25, 84, 82], ⟨456, true, (71683/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [53, 78, 24, 64, 8, 9], ⟨17, true, (40601/250000)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (40601/250000)⟩, ⟨456, true, (71683/500000)⟩, ⟨67, true, (136889/1000000)⟩, ⟨236, true, (3821/31250)⟩, ⟨137, false, (115731/200000)⟩, ⟨347, true, (199201/1000000)⟩, ⟨267, true, (54639/500000)⟩, ⟨468, true, (129433/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨17, true, (40601/250000)⟩, ⟨456, true, (71683/500000)⟩, ⟨67, true, (136889/1000000)⟩, ⟨236, true, (3821/31250)⟩, ⟨137, false, (115731/200000)⟩, ⟨347, true, (199201/1000000)⟩, ⟨267, true, (54639/500000)⟩, ⟨468, true, (129433/1000000)⟩, ⟨167, true, (128523/1000000)⟩, ⟨13, true, (348363/1000000)⟩, ⟨34, true, (334481/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨269, true, (71627/500000)⟩, ⟨248, true, (69931/500000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (437039/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨149, false, (527528311281/1000000000000)⟩, ⟨145, false, (8825771/15687500)⟩, ⟨289, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 19, 52, 53, 54, 57, 61, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 32, 35, 38, 10, 52, 9], ⟨37, true, (369041/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [23, 30, 34, 36, 8, 31, 12], ⟨678, true, (114931/1000000)⟩⟩, ⟨.polynomial 43, [52, 2, 34], ⟨15, true, (87101/250000)⟩⟩, ⟨.polynomial 65, [6, 9, 44], ⟨237, true, (6491/20000)⟩⟩, ⟨.polynomial 45, [7, 16, 44], ⟨239, true, (179263/500000)⟩⟩, ⟨.polynomial 46, [52, 50, 6], ⟨245, true, (164683/500000)⟩⟩, ⟨.polynomial 0, [11, 45, 39], ⟨349, true, (385201/1000000)⟩⟩, ⟨.polynomial 48, [49, 48, 15], ⟨137, true, (314523/1000000)⟩⟩]
def state53 : List Endpoint := [⟨137, true, (314523/1000000)⟩, ⟨349, true, (385201/1000000)⟩, ⟨245, true, (164683/500000)⟩, ⟨239, true, (179263/500000)⟩, ⟨237, true, (6491/20000)⟩, ⟨15, true, (87101/250000)⟩, ⟨678, true, (114931/1000000)⟩, ⟨37, true, (369041/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [56, 54, 3, 21, 32], ⟨234, true, (65423/500000)⟩⟩, ⟨.polynomial 68, [18, 50, 8, 51, 13], ⟨36, true, (115299/1000000)⟩⟩, ⟨.polynomial 55, [1, 47, 4, 54, 29], ⟨248, true, (34967/250000)⟩⟩, ⟨.polynomial 56, [55, 47, 4, 48, 30], ⟨489, true, (29067/200000)⟩⟩, ⟨.polynomial 58, [21, 44, 9, 4, 28], ⟨17, true, (2538/15625)⟩⟩, ⟨.polynomial 15, [56, 28, 10, 16, 22, 58, 40], ⟨126, true, (181011/1000000)⟩⟩, ⟨.polynomial 61, [3, 54, 2, 17, 60, 31, 38], ⟨346, true, (126231/1000000)⟩⟩, ⟨.polynomial 22, [67, 44, 12, 54, 24, 46, 31], ⟨79, true, (13049/100000)⟩⟩]
def state54 : List Endpoint := [⟨79, true, (13049/100000)⟩, ⟨346, true, (126231/1000000)⟩, ⟨126, true, (181011/1000000)⟩, ⟨17, true, (2538/15625)⟩, ⟨489, true, (29067/200000)⟩, ⟨248, true, (34967/250000)⟩, ⟨36, true, (115299/1000000)⟩, ⟨234, true, (65423/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨79, true, (13049/100000)⟩, ⟨346, true, (126231/1000000)⟩, ⟨126, true, (181011/1000000)⟩, ⟨17, true, (2538/15625)⟩, ⟨36, true, (115299/1000000)⟩, ⟨137, true, (314523/1000000)⟩, ⟨245, true, (164683/500000)⟩, ⟨237, true, (6491/20000)⟩, ⟨678, true, (114931/1000000)⟩, ⟨67, true, (136889/1000000)⟩, ⟨24, true, (19159/62500)⟩, ⟨26, true, (3767/31250)⟩, ⟨135, false, (437039/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 6, 8, 10, 12, 14, 18, 30, 31, 32, 34, 35, 36, 37, 41, 42, 44, 47, 48, 49, 50, 51, 55, 57, 58, 61, 62, 64, 65, 66, 67, 69] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 24, [32, 3, 21], ⟨15, true, (21777/62500)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (21777/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [21, 3, 35, 6, 5, 7, 26], ⟨167, true, (128537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [21, 24, 6, 35, 14, 31, 5], ⟨267, true, (109283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [21, 24, 4, 36, 14, 10, 33], ⟨247, true, (365653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 13, 36, 14, 39, 12, 35], ⟨236, true, (61137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 27, 11, 22, 4, 5], ⟨17, true, (3249/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 28, 12, 23, 21, 22], ⟨347, false, (494957/1000000)⟩⟩]
def state55 : List Endpoint := [⟨347, false, (494957/1000000)⟩, ⟨17, true, (3249/20000)⟩, ⟨236, true, (61137/500000)⟩, ⟨247, true, (365653/1000000)⟩, ⟨267, true, (109283/1000000)⟩, ⟨167, true, (128537/1000000)⟩, ⟨13, true, (21777/62500)⟩, ⟨15, true, (21777/62500)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [40, 1, 29], ⟨15, true, (6969/20000)⟩⟩, ⟨.polynomial 65, [3, 5, 35], ⟨237, true, (324557/1000000)⟩⟩, ⟨.polynomial 48, [37, 36, 7], ⟨137, true, (314537/1000000)⟩⟩, ⟨.polynomial 58, [9, 32, 2, 0, 23], ⟨17, true, (81231/500000)⟩⟩, ⟨.polynomial 66, [2, 34, 7, 37, 4], ⟨279, true, (129687/1000000)⟩⟩, ⟨.polynomial 24, [45, 1, 34], ⟨15, true, (174231/500000)⟩⟩, ⟨.polynomial 38, [0], ⟨13, true, (174231/500000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (174231/500000)⟩, ⟨15, true, (174231/500000)⟩, ⟨279, true, (129687/1000000)⟩, ⟨17, true, (81231/500000)⟩, ⟨137, true, (314537/1000000)⟩, ⟨237, true, (324557/1000000)⟩, ⟨15, true, (6969/20000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-174231/500000),[])]
def factor1 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-129687/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (174231/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((174231/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (129687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((129687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(253103/500000)), ((529671/1000000),(220/251)), ((85123/200000),(220/251)), ((529671/1000000),(220/251)), ((521069/1000000),(220/251)), ((152221/500000),(87991/125000)), ((43301/200000),(295991/500000)), ((232417/1000000),(161721/250000)), ((69039/125000),(220/251)), ((702049/1000000),1), ((31/251),(561063/1000000)), ((31/251),(508989/1000000)), ((751483/1000000),1)]

def cutGroup0 : List Cut := [⟨0,5,true,(521069/1000000)⟩, ⟨1,13,true,(751483/1000000)⟩, ⟨2,8,true,(232417/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hbox hs hstate56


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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmp
