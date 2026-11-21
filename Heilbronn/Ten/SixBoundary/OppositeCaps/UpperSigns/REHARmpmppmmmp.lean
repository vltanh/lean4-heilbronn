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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmppmmm

/-! The scalar contradiction of the RE/HA route Rmpmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmmmp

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-111436243839/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-79209316587/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-33635331541/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-36752628009/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((7338383817/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-273435754747/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-27865328727/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11695929391/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-178303/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((18484843321/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((22832249289/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3589499451/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-36668288621/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨158, false, (30737903339/40000000000)⟩, ⟨138, false, (39699040963/62500000000)⟩, ⟨136, false, (314902504203/500000000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨135, false, (202778509/244140625)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨235, false, (640149/1000000)⟩, ⟨59, false, (581440792003/1000000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨45, false, (298740329173/500000000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨35, false, (53384885503/62500000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨12, false, (77658170643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (103123916597/500000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (54899713627/125000000000)⟩, ⟨249, true, (416353646427/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (195478129781/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (26691777/100000000)⟩, ⟨36, true, (111436243839/500000000000)⟩, ⟨35, true, (292507/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (72571017257/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (30737903339/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((30737903339/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (39699040963/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((39699040963/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (314902504203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((314902504203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (207493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((207493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (202778509/244140625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((202778509/244140625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (416027075851/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((416027075851/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (207493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((207493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (59986428021/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((59986428021/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21290263027/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21290263027/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (141453580411/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((141453580411/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (640149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((640149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (581440792003/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((581440792003/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (854747/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((854747/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (23264338531/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((23264338531/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (199452126191/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((199452126191/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (83059/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((83059/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (718279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((718279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (298740329173/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((298740329173/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (464038210811/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((464038210811/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (618947478811/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((618947478811/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (53384885503/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((53384885503/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1885053463/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1885053463/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (262931223213/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((262931223213/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (88550886643/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((88550886643/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (77658170643/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((77658170643/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1300209589/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1300209589/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (312336319/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((312336319/500000000))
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
    floor_seed hs (5,1,8) true (16658222891/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-16658222891/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (103123916597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-103123916597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (83972924149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-83972924149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (292507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-292507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (54899713627/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-54899713627/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (416353646427/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-416353646427/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (195478129781/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-195478129781/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (26691777/100000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-26691777/100000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (111436243839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-111436243839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (292507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-292507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (72571017257/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmppmmm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-72571017257/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (-1,[58, 79]), (1,[59, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(-1,[35, 568]), (1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (-1,[57, 358]), (1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(-1,[57, 138]), (-1,[578, 13]), (1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (-1,[57]), (1,[37]), (1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 2 1 6 9
def clause : Clause := [[(-1,[126, 359]), (-1,[169, 235]), (1,[269, 135]), (-1,[129, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,4,7,9⟩
def clause : Clause := [[(-1,[24, 79]), (1,[27, 49]), (-1,[29, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 6 0 3 8 9
def clause : Clause := [[(-1,[38, 569]), (1,[389, 56]), (-1,[89, 356]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (1,[67]), (-1,[57]), (1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 66, 54], ⟨24, true, (165571/500000)⟩⟩, ⟨.polynomial 0, [27, 67, 55], ⟨26, false, (438673/1000000)⟩⟩, ⟨.polynomial 1, [24, 62, 52], ⟨27, false, (339863/1000000)⟩⟩, ⟨.polynomial 2, [9, 47, 42], ⟨346, false, (114493/500000)⟩⟩, ⟨.polynomial 3, [8, 46, 38], ⟨357, false, (644581/1000000)⟩⟩, ⟨.polynomial 4, [80, 68, 76, 75, 30], ⟨39, true, (290977/1000000)⟩⟩, ⟨.polynomial 5, [76, 66, 0, 71, 17], ⟨37, true, (8757/62500)⟩⟩, ⟨.polynomial 6, [72, 66, 71, 67, 18], ⟨78, true, (107157/1000000)⟩⟩]
def state0 : List Endpoint := [⟨78, true, (107157/1000000)⟩, ⟨37, true, (8757/62500)⟩, ⟨39, true, (290977/1000000)⟩, ⟨357, false, (644581/1000000)⟩, ⟨346, false, (114493/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨24, true, (165571/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [83, 63, 82, 66, 34], ⟨123, true, (58583/500000)⟩⟩, ⟨.polynomial 8, [84, 52, 79, 65, 19], ⟨38, true, (62761/500000)⟩⟩, ⟨.polynomial 8, [85, 53, 80, 66, 28], ⟨235, true, (4329/25000)⟩⟩, ⟨.polynomial 9, [2, 57, 67, 59, 12], ⟨234, true, (59383/500000)⟩⟩, ⟨.polynomial 10, [60, 56, 59, 57, 18], ⟨136, true, (35829/125000)⟩⟩, ⟨.polynomial 11, [80, 67, 79, 68, 39], ⟨146, true, (72429/500000)⟩⟩, ⟨.polynomial 12, [2, 0, 68, 62, 22], ⟨346, true, (9599/100000)⟩⟩, ⟨.polynomial 13, [85, 52, 78, 64, 32], ⟨359, true, (221341/1000000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (221341/1000000)⟩, ⟨346, true, (9599/100000)⟩, ⟨146, true, (72429/500000)⟩, ⟨136, true, (35829/125000)⟩, ⟨234, true, (59383/500000)⟩, ⟨235, true, (4329/25000)⟩, ⟨38, true, (62761/500000)⟩, ⟨123, true, (58583/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [86, 47, 80, 60, 19], ⟨56, true, (109359/500000)⟩⟩, ⟨.polynomial 15, [65, 46, 59, 3, 19], ⟨147, true, (123869/1000000)⟩⟩, ⟨.polynomial 16, [63, 47, 60, 53, 20], ⟨157, true, (116841/1000000)⟩⟩, ⟨.polynomial 17, [90, 56, 82, 72, 33], ⟨259, true, (57/320)⟩⟩, ⟨.polynomial 18, [7, 85, 49, 90, 62, 3, 33], ⟨367, true, (3487/20000)⟩⟩, ⟨.polynomial 19, [70, 83, 61, 14, 69, 86, 25], ⟨47, true, (137277/1000000)⟩⟩, ⟨.polynomial 20, [20, 28, 21, 66, 88, 11, 92], ⟨246, false, (231009/1000000)⟩⟩, ⟨.polynomial 20, [22, 67, 77, 93, 89, 12, 29], ⟨26, true, (6103/25000)⟩⟩]
def state2 : List Endpoint := [⟨26, true, (6103/25000)⟩, ⟨246, false, (231009/1000000)⟩, ⟨47, true, (137277/1000000)⟩, ⟨367, true, (3487/20000)⟩, ⟨259, true, (57/320)⟩, ⟨157, true, (116841/1000000)⟩, ⟨147, true, (123869/1000000)⟩, ⟨56, true, (109359/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [79, 68, 10, 13, 78, 69, 30], ⟨126, true, (86769/250000)⟩⟩, ⟨.polynomial 22, [14, 11, 69, 80, 82, 65, 30], ⟨256, true, (126487/1000000)⟩⟩, ⟨.polynomial 23, [101, 62, 82, 92, 16, 80, 22], ⟨28, true, (126521/1000000)⟩⟩, ⟨.polynomial 24, [15, 60, 82, 70, 18, 65, 32], ⟨258, true, (293359/1000000)⟩⟩, ⟨.polynomial 25, [98, 55, 93, 69, 21, 59, 23], ⟨68, true, (118039/1000000)⟩⟩, ⟨.polynomial 26, [104, 59, 18, 89, 99, 79, 54], ⟨379, true, (121763/1000000)⟩⟩, ⟨.polynomial 27, [2, 90, 94, 80, 3, 60, 55], ⟨789, true, (115993/1000000)⟩⟩, ⟨.polynomial 28, [7, 97, 85], ⟨24, true, (10753/25000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (10753/25000)⟩, ⟨789, true, (115993/1000000)⟩, ⟨379, true, (121763/1000000)⟩, ⟨68, true, (118039/1000000)⟩, ⟨258, true, (293359/1000000)⟩, ⟨28, true, (126521/1000000)⟩, ⟨256, true, (126487/1000000)⟩, ⟨126, true, (86769/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [101, 98, 17], ⟨34, true, (205931/500000)⟩⟩, ⟨.polynomial 30, [11, 95, 15], ⟨14, true, (177073/500000)⟩⟩, ⟨.polynomial 31, [99, 96, 15], ⟨15, true, (302841/1000000)⟩⟩, ⟨.polynomial 32, [18, 6, 66], ⟨58, true, (429757/1000000)⟩⟩, ⟨.polynomial 33, [28, 96, 5], ⟨89, true, (6323/20000)⟩⟩, ⟨.polynomial 34, [91, 11, 76], ⟨245, true, (312487/1000000)⟩⟩, ⟨.polynomial 35, [23, 82, 77], ⟨345, true, (28199/100000)⟩⟩, ⟨.polynomial 36, [81, 18, 68], ⟨136, true, (7207/20000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (7207/20000)⟩, ⟨345, true, (28199/100000)⟩, ⟨245, true, (312487/1000000)⟩, ⟨89, true, (6323/20000)⟩, ⟨58, true, (429757/1000000)⟩, ⟨15, true, (302841/1000000)⟩, ⟨14, true, (177073/500000)⟩, ⟨34, true, (205931/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, true, (7207/20000)⟩, ⟨345, true, (28199/100000)⟩, ⟨245, true, (312487/1000000)⟩, ⟨89, true, (6323/20000)⟩, ⟨58, true, (429757/1000000)⟩, ⟨15, true, (302841/1000000)⟩, ⟨14, true, (177073/500000)⟩, ⟨34, true, (205931/500000)⟩, ⟨24, true, (10753/25000)⟩, ⟨379, true, (121763/1000000)⟩, ⟨256, true, (126487/1000000)⟩, ⟨126, true, (86769/250000)⟩, ⟨26, true, (6103/25000)⟩, ⟨246, false, (231009/1000000)⟩, ⟨47, true, (137277/1000000)⟩, ⟨367, true, (3487/20000)⟩, ⟨259, true, (57/320)⟩, ⟨157, true, (116841/1000000)⟩, ⟨147, true, (123869/1000000)⟩, ⟨359, true, (221341/1000000)⟩, ⟨346, true, (9599/100000)⟩, ⟨234, true, (59383/500000)⟩, ⟨235, true, (4329/25000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨158, false, (30737903339/40000000000)⟩, ⟨138, false, (39699040963/62500000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨235, false, (640149/1000000)⟩, ⟨59, false, (581440792003/1000000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨35, false, (53384885503/62500000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨12, false, (77658170643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (54899713627/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (26691777/100000000)⟩, ⟨36, true, (111436243839/500000000000)⟩, ⟨35, true, (292507/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 37, 38, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 76, 77, 79, 80, 82, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 96, 100, 101, 102, 103, 105, 106, 108, 109, 110, 112, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [59, 9, 50], ⟨139, true, (307763/1000000)⟩⟩, ⟨.polynomial 38, [22], ⟨123, true, (59383/500000)⟩⟩, ⟨.polynomial 39, [7], ⟨13, true, (302841/1000000)⟩⟩, ⟨.polynomial 40, [67], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (71801/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [53, 73, 81, 17, 87, 48], ⟨36, false, (257831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [54, 74, 82, 18, 52, 45], ⟨16, false, (70277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [55, 75, 83, 19, 88, 38], ⟨126, false, (584193/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, false, (584193/1000000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨135, false, (71801/100000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (302841/1000000)⟩, ⟨123, true, (59383/500000)⟩, ⟨139, true, (307763/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 76, 84, 20, 5, 6, 36], ⟨136, false, (260769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [57, 77, 85, 21, 15, 78], ⟨146, true, (31209/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [58, 78, 86, 22, 84, 26, 66], ⟨569, true, (33341/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 76, 82, 91, 88, 13, 67], ⟨457, true, (81287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 32, 88, 90, 17, 74, 70], ⟨156, true, (236559/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 31, 86, 27, 87, 69, 66], ⟨579, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [50, 31, 87, 89, 96, 36, 12], ⟨237, true, (109937/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 32, 88, 90, 23, 17, 84], ⟨247, true, (397123/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (397123/1000000)⟩, ⟨237, true, (109937/1000000)⟩, ⟨579, true, (31269/250000)⟩, ⟨156, true, (236559/1000000)⟩, ⟨457, true, (81287/500000)⟩, ⟨569, true, (33341/250000)⟩, ⟨146, true, (31209/200000)⟩, ⟨136, false, (260769/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 33, 89, 91, 28, 26, 27], ⟨267, true, (185391/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 34, 90, 92, 24, 18, 81], ⟨347, true, (373961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 35, 91, 93, 94, 75, 8], ⟨467, true, (2577/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,8, false⟩, [53, 5, 90, 94, 23, 22], ⟨78, true, (23861/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [13, 71, 92, 93, 94, 73, 9], ⟨579, true, (32611/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [53, 78, 31, 89, 91, 84, 81], ⟨368, true, (123571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 12, 33, 90, 43, 86], ⟨346, true, (1951/20000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [15, 74, 6, 89, 105, 64, 17], ⟨37, false, (30573/62500)⟩⟩]
def state7 : List Endpoint := [⟨37, false, (30573/62500)⟩, ⟨346, true, (1951/20000)⟩, ⟨368, true, (123571/1000000)⟩, ⟨579, true, (32611/250000)⟩, ⟨78, true, (23861/200000)⟩, ⟨467, true, (2577/25000)⟩, ⟨347, true, (373961/1000000)⟩, ⟨267, true, (185391/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [16, 75, 7, 90, 93, 14], ⟨147, true, (67661/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [55, 75, 90, 91, 47, 87, 44], ⟨357, true, (262311/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [56, 76, 91, 92, 36, 13, 15], ⟨567, true, (2983/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [56, 84, 88, 4, 24, 33, 32], ⟨16, true, (157169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [56, 3, 87, 10, 110, 36, 109], ⟨27, true, (3267/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [24, 46, 88, 3, 108, 26], ⟨37, true, (18641/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,7, true⟩, [57, 82, 8, 91, 0, 105, 10], ⟨67, true, (29957/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [58, 83, 9, 92, 58], ⟨568, false, (39683/200000)⟩⟩]
def state8 : List Endpoint := [⟨568, false, (39683/200000)⟩, ⟨67, true, (29957/250000)⟩, ⟨37, true, (18641/100000)⟩, ⟨27, true, (3267/25000)⟩, ⟨16, true, (157169/500000)⟩, ⟨567, true, (2983/20000)⟩, ⟨357, true, (262311/1000000)⟩, ⟨147, true, (67661/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨568, false, (39683/200000)⟩, ⟨67, true, (29957/250000)⟩, ⟨27, true, (3267/25000)⟩, ⟨16, true, (157169/500000)⟩, ⟨567, true, (2983/20000)⟩, ⟨37, false, (30573/62500)⟩, ⟨346, true, (1951/20000)⟩, ⟨368, true, (123571/1000000)⟩, ⟨579, true, (32611/250000)⟩, ⟨467, true, (2577/25000)⟩, ⟨247, true, (397123/1000000)⟩, ⟨237, true, (109937/1000000)⟩, ⟨156, true, (236559/1000000)⟩, ⟨457, true, (81287/500000)⟩, ⟨146, true, (31209/200000)⟩, ⟨136, false, (260769/500000)⟩, ⟨126, false, (584193/1000000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨135, false, (71801/100000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (302841/1000000)⟩, ⟨139, true, (307763/1000000)⟩, ⟨136, true, (7207/20000)⟩, ⟨245, true, (312487/1000000)⟩, ⟨24, true, (10753/25000)⟩, ⟨246, false, (231009/1000000)⟩, ⟨47, true, (137277/1000000)⟩, ⟨367, true, (3487/20000)⟩, ⟨234, true, (59383/500000)⟩, ⟨235, true, (4329/25000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨158, false, (30737903339/40000000000)⟩, ⟨138, false, (39699040963/62500000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨235, false, (640149/1000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨35, false, (53384885503/62500000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (54899713627/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 8, 9, 10, 11, 13, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 40, 45, 46, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 107, 108, 111, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 57, 28, 65, 21, 3], ⟨17, true, (55027/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [16, 58, 29, 66, 30, 40, 27], ⟨247, false, (56791/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 59, 30, 67, 21, 68], ⟨357, false, (222679/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 60, 31, 68, 72, 17], ⟨147, true, (75789/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 61, 32, 69, 71, 16], ⟨157, true, (146501/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,8, false⟩, [20, 62, 33, 70, 40, 38, 5], ⟨578, false, (150943/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 61, 64, 10, 36, 17, 80], ⟨236, true, (26989/250000)⟩⟩, ⟨.polynomial 42, [80, 45], ⟨249, true, (17437/40000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (17437/40000)⟩, ⟨236, true, (26989/250000)⟩, ⟨578, false, (150943/250000)⟩, ⟨157, true, (146501/1000000)⟩, ⟨147, true, (75789/500000)⟩, ⟨357, false, (222679/500000)⟩, ⟨247, false, (56791/100000)⟩, ⟨17, true, (55027/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [17, 65], ⟨124, true, (70293/100000)⟩⟩, ⟨.polynomial 44, [18, 66], ⟨134, true, (70293/100000)⟩⟩, ⟨.polynomial 1, [12, 85, 80], ⟨29, true, (7917/25000)⟩⟩, ⟨.polynomial 45, [38, 10, 7], ⟨14, true, (398909/1000000)⟩⟩, ⟨.polynomial 46, [88, 11, 7], ⟨15, true, (69911/200000)⟩⟩, ⟨.polynomial 47, [89, 88, 21], ⟨59, true, (79111/250000)⟩⟩, ⟨.polynomial 48, [13, 15, 71], ⟨16, true, (161441/500000)⟩⟩, ⟨.polynomial 2, [21, 81, 78], ⟨345, true, (5671/20000)⟩⟩]
def state10 : List Endpoint := [⟨345, true, (5671/20000)⟩, ⟨16, true, (161441/500000)⟩, ⟨59, true, (79111/250000)⟩, ⟨15, true, (69911/200000)⟩, ⟨14, true, (398909/1000000)⟩, ⟨29, true, (7917/25000)⟩, ⟨134, true, (70293/100000)⟩, ⟨124, true, (70293/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 49, [82, 23, 74], ⟨358, true, (309571/1000000)⟩⟩, ⟨.polynomial 50, [21, 75, 72], ⟨578, true, (6703/20000)⟩⟩, ⟨.polynomial 51, [98, 10, 7, 47, 72], ⟨239, true, (31277/250000)⟩⟩, ⟨.polynomial 52, [99, 9, 40, 48, 69], ⟨123, true, (67199/500000)⟩⟩, ⟨.polynomial 8, [100, 3, 98, 94, 61], ⟨38, true, (32491/250000)⟩⟩, ⟨.polynomial 8, [101, 4, 99, 95, 68], ⟨235, true, (179287/1000000)⟩⟩, ⟨.polynomial 53, [43, 5, 1, 89, 71], ⟨138, true, (19877/100000)⟩⟩, ⟨.polynomial 9, [3, 91, 97, 13, 57], ⟨234, true, (30649/250000)⟩⟩]
def state11 : List Endpoint := [⟨234, true, (30649/250000)⟩, ⟨138, true, (19877/100000)⟩, ⟨235, true, (179287/1000000)⟩, ⟨38, true, (32491/250000)⟩, ⟨123, true, (67199/500000)⟩, ⟨239, true, (31277/250000)⟩, ⟨578, true, (6703/20000)⟩, ⟨358, true, (309571/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [12, 96, 101, 15, 78], ⟨146, true, (164039/1000000)⟩⟩, ⟨.polynomial 12, [1, 0, 97, 15, 64], ⟨346, true, (50189/500000)⟩⟩, ⟨.polynomial 54, [104, 90, 13, 10, 45], ⟨45, true, (859/3125)⟩⟩, ⟨.polynomial 55, [105, 39, 14, 93, 46], ⟨56, true, (238017/1000000)⟩⟩, ⟨.polynomial 56, [106, 10, 104, 11, 25], ⟨58, true, (504891/1000000)⟩⟩, ⟨.polynomial 56, [107, 11, 105, 12, 71], ⟨357, true, (263069/1000000)⟩⟩, ⟨.polynomial 57, [54, 89, 101, 92, 50], ⟨259, true, (228453/1000000)⟩⟩, ⟨.polynomial 58, [15, 90, 98, 93, 51], ⟨359, true, (10559/40000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (10559/40000)⟩, ⟨259, true, (228453/1000000)⟩, ⟨357, true, (263069/1000000)⟩, ⟨58, true, (504891/1000000)⟩, ⟨56, true, (238017/1000000)⟩, ⟨45, true, (859/3125)⟩, ⟨346, true, (50189/500000)⟩, ⟨146, true, (164039/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [53, 89, 17, 97, 47], ⟨17, true, (55789/500000)⟩⟩, ⟨.polynomial 60, [13, 29, 24, 98, 69], ⟨127, true, (103051/1000000)⟩⟩, ⟨.polynomial 61, [24, 93, 56, 98, 53], ⟨149, true, (163033/1000000)⟩⟩, ⟨.polynomial 15, [25, 92, 100, 10, 50], ⟨147, true, (38649/250000)⟩⟩, ⟨.polynomial 62, [13, 95, 58, 96, 55], ⟨189, true, (3371/20000)⟩⟩, ⟨.polynomial 18, [60, 113, 94, 115, 102, 9, 80], ⟨367, true, (23653/125000)⟩⟩, ⟨.polynomial 63, [59, 110, 61, 63, 23, 14, 77], ⟨36, true, (261553/1000000)⟩⟩, ⟨.polynomial 64, [60, 49, 104, 64, 6, 15, 78], ⟨37, true, (102127/500000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (102127/500000)⟩, ⟨36, true, (261553/1000000)⟩, ⟨367, true, (23653/125000)⟩, ⟨189, true, (3371/20000)⟩, ⟨147, true, (38649/250000)⟩, ⟨149, true, (163033/1000000)⟩, ⟨127, true, (103051/1000000)⟩, ⟨17, true, (55789/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [13, 110, 102, 42, 26, 50, 84], ⟨257, true, (204791/1000000)⟩⟩, ⟨.polynomial 20, [73, 78, 66, 107, 118, 19, 119], ⟨246, false, (2143/10000)⟩⟩, ⟨.polynomial 20, [67, 108, 114, 120, 119, 20, 79], ⟨26, true, (133837/500000)⟩⟩, ⟨.polynomial 66, [115, 13, 52, 21, 53, 109, 80], ⟨267, true, (38497/200000)⟩⟩, ⟨.polynomial 67, [17, 109, 57, 65, 120, 34, 63], ⟨47, true, (9761/50000)⟩⟩, ⟨.polynomial 68, [17, 110, 49, 66, 121, 68, 64], ⟨67, true, (140411/1000000)⟩⟩, ⟨.polynomial 69, [122, 23, 28, 67, 17, 111, 65], ⟨78, true, (93/400)⟩⟩, ⟨.polynomial 22, [25, 22, 113, 38, 40, 111, 83], ⟨256, true, (16963/125000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (16963/125000)⟩, ⟨78, true, (93/400)⟩, ⟨67, true, (140411/1000000)⟩, ⟨47, true, (9761/50000)⟩, ⟨267, true, (38497/200000)⟩, ⟨26, true, (133837/500000)⟩, ⟨246, false, (2143/10000)⟩, ⟨257, true, (204791/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨256, true, (16963/125000)⟩, ⟨78, true, (93/400)⟩, ⟨67, true, (140411/1000000)⟩, ⟨47, true, (9761/50000)⟩, ⟨267, true, (38497/200000)⟩, ⟨26, true, (133837/500000)⟩, ⟨246, false, (2143/10000)⟩, ⟨257, true, (204791/1000000)⟩, ⟨37, true, (102127/500000)⟩, ⟨36, true, (261553/1000000)⟩, ⟨367, true, (23653/125000)⟩, ⟨189, true, (3371/20000)⟩, ⟨147, true, (38649/250000)⟩, ⟨149, true, (163033/1000000)⟩, ⟨127, true, (103051/1000000)⟩, ⟨17, true, (55789/500000)⟩, ⟨359, true, (10559/40000)⟩, ⟨259, true, (228453/1000000)⟩, ⟨56, true, (238017/1000000)⟩, ⟨45, true, (859/3125)⟩, ⟨346, true, (50189/500000)⟩, ⟨234, true, (30649/250000)⟩, ⟨235, true, (179287/1000000)⟩, ⟨123, true, (67199/500000)⟩, ⟨239, true, (31277/250000)⟩, ⟨358, true, (309571/1000000)⟩, ⟨345, true, (5671/20000)⟩, ⟨59, true, (79111/250000)⟩, ⟨134, true, (70293/100000)⟩, ⟨124, true, (70293/100000)⟩, ⟨249, true, (17437/40000)⟩, ⟨157, true, (146501/1000000)⟩, ⟨357, false, (222679/500000)⟩, ⟨247, false, (56791/100000)⟩, ⟨27, true, (3267/25000)⟩, ⟨37, false, (30573/62500)⟩, ⟨368, true, (123571/1000000)⟩, ⟨579, true, (32611/250000)⟩, ⟨126, false, (584193/1000000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨135, false, (71801/100000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨235, false, (640149/1000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 28, 29, 31, 32, 34, 38, 39, 40, 43, 45, 46, 50, 53, 55, 56, 64, 65, 66, 67, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 122, 123, 124, 125, 126, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [83, 63, 81, 36, 8, 66, 32], ⟨68, true, (190619/1000000)⟩⟩, ⟨.polynomial 26, [86, 38, 23, 81, 84, 78, 62], ⟨379, true, (31999/250000)⟩⟩, ⟨.polynomial 70, [28, 66, 74, 0, 30, 39, 43], ⟨479, true, (194369/1000000)⟩⟩, ⟨.polynomial 28, [8, 85, 81], ⟨24, true, (226837/500000)⟩⟩, ⟨.polynomial 29, [13, 86, 24], ⟨34, true, (454931/1000000)⟩⟩, ⟨.polynomial 71, [40, 86, 37], ⟨35, false, (420763/500000)⟩⟩, ⟨.polynomial 71, [89, 87, 38], ⟨37, true, (14541/62500)⟩⟩, ⟨.polynomial 30, [10, 22, 19], ⟨14, true, (230697/500000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (230697/500000)⟩, ⟨37, true, (14541/62500)⟩, ⟨35, false, (420763/500000)⟩, ⟨34, true, (454931/1000000)⟩, ⟨24, true, (226837/500000)⟩, ⟨479, true, (194369/1000000)⟩, ⟨379, true, (31999/250000)⟩, ⟨68, true, (190619/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 72, [90, 7, 77], ⟨48, true, (376619/1000000)⟩⟩, ⟨.polynomial 73, [12, 89, 6], ⟨49, true, (482589/1000000)⟩⟩, ⟨.polynomial 31, [91, 25, 41], ⟨15, true, (351079/1000000)⟩⟩, ⟨.polynomial 32, [29, 10, 77], ⟨58, true, (130409/250000)⟩⟩, ⟨.polynomial 34, [90, 12, 83], ⟨245, true, (40213/125000)⟩⟩, ⟨.polynomial 74, [27, 17, 78], ⟨126, true, (48567/125000)⟩⟩, ⟨.polynomial 35, [34, 88, 85], ⟨345, true, (143189/500000)⟩⟩, ⟨.polynomial 36, [88, 25, 80], ⟨136, true, (46903/125000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (46903/125000)⟩, ⟨345, true, (143189/500000)⟩, ⟨126, true, (48567/125000)⟩, ⟨245, true, (40213/125000)⟩, ⟨58, true, (130409/250000)⟩, ⟨15, true, (351079/1000000)⟩, ⟨49, true, (482589/1000000)⟩, ⟨48, true, (376619/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [89, 14, 80], ⟨139, true, (78499/250000)⟩⟩, ⟨.polynomial 75, [13, 71], ⟨28, true, (158997/1000000)⟩⟩, ⟨.polynomial 76, [9, 80], ⟨248, true, (36661/250000)⟩⟩, ⟨.polynomial 39, [8], ⟨13, true, (351079/1000000)⟩⟩, ⟨.polynomial 40, [48], ⟨145, false, (29707/100000)⟩⟩, ⟨.polynomial 41, [6], ⟨135, false, (356811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [84, 100, 104, 27, 2, 45, 67], ⟨136, false, (512029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [85, 101, 105, 28, 15, 52], ⟨146, true, (86671/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (86671/500000)⟩, ⟨136, false, (512029/1000000)⟩, ⟨135, false, (356811/500000)⟩, ⟨145, false, (29707/100000)⟩, ⟨13, true, (351079/1000000)⟩, ⟨248, true, (36661/250000)⟩, ⟨28, true, (158997/1000000)⟩, ⟨139, true, (78499/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [86, 102, 106, 29, 14, 54], ⟨469, true, (68373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [87, 103, 107, 30, 52, 42, 95], ⟨569, true, (146431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [85, 103, 106, 60, 45, 13, 96], ⟨457, true, (41403/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [85, 47, 109, 36, 16, 102, 99], ⟨156, true, (48753/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [83, 40, 43, 31, 55, 98, 95], ⟨579, true, (35273/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [81, 60, 44, 110, 25, 16, 58], ⟨247, true, (12997/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 61, 45, 111, 35, 30, 16], ⟨267, true, (104687/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 62, 46, 112, 26, 16, 59], ⟨347, true, (395441/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (395441/1000000)⟩, ⟨267, true, (104687/500000)⟩, ⟨247, true, (12997/31250)⟩, ⟨579, true, (35273/250000)⟩, ⟨156, true, (48753/200000)⟩, ⟨457, true, (41403/250000)⟩, ⟨569, true, (146431/1000000)⟩, ⟨469, true, (68373/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [84, 63, 47, 113, 114, 103, 8], ⟨467, true, (52923/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 99, 32, 51, 118, 55, 112], ⟨236, true, (112243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [73, 99, 36, 49, 24, 47, 9], ⟨479, true, (200519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [84, 106, 35, 113, 114, 111, 60], ⟨368, true, (32149/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [84, 12, 22, 114, 57, 64], ⟨346, true, (101717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [70, 4, 6, 115, 86, 44], ⟨256, false, (167083/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [76, 103, 7, 52, 123, 95, 78], ⟨37, false, (487391/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [86, 103, 116, 53, 39, 11, 13], ⟨567, true, (158949/1000000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (158949/1000000)⟩, ⟨37, false, (487391/1000000)⟩, ⟨256, false, (167083/500000)⟩, ⟨346, true, (101717/1000000)⟩, ⟨368, true, (32149/250000)⟩, ⟨479, true, (200519/1000000)⟩, ⟨236, true, (112243/1000000)⟩, ⟨467, true, (52923/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨567, true, (158949/1000000)⟩, ⟨37, false, (487391/1000000)⟩, ⟨256, false, (167083/500000)⟩, ⟨346, true, (101717/1000000)⟩, ⟨368, true, (32149/250000)⟩, ⟨479, true, (200519/1000000)⟩, ⟨236, true, (112243/1000000)⟩, ⟨467, true, (52923/500000)⟩, ⟨347, true, (395441/1000000)⟩, ⟨267, true, (104687/500000)⟩, ⟨247, true, (12997/31250)⟩, ⟨579, true, (35273/250000)⟩, ⟨156, true, (48753/200000)⟩, ⟨457, true, (41403/250000)⟩, ⟨469, true, (68373/500000)⟩, ⟨146, true, (86671/500000)⟩, ⟨136, false, (512029/1000000)⟩, ⟨135, false, (356811/500000)⟩, ⟨145, false, (29707/100000)⟩, ⟨13, true, (351079/1000000)⟩, ⟨248, true, (36661/250000)⟩, ⟨28, true, (158997/1000000)⟩, ⟨139, true, (78499/250000)⟩, ⟨136, true, (46903/125000)⟩, ⟨245, true, (40213/125000)⟩, ⟨58, true, (130409/250000)⟩, ⟨15, true, (351079/1000000)⟩, ⟨14, true, (230697/500000)⟩, ⟨37, true, (14541/62500)⟩, ⟨35, false, (420763/500000)⟩, ⟨24, true, (226837/500000)⟩, ⟨68, true, (190619/1000000)⟩, ⟨78, true, (93/400)⟩, ⟨47, true, (9761/50000)⟩, ⟨246, false, (2143/10000)⟩, ⟨257, true, (204791/1000000)⟩, ⟨367, true, (23653/125000)⟩, ⟨189, true, (3371/20000)⟩, ⟨147, true, (38649/250000)⟩, ⟨359, true, (10559/40000)⟩, ⟨259, true, (228453/1000000)⟩, ⟨234, true, (30649/250000)⟩, ⟨123, true, (67199/500000)⟩, ⟨239, true, (31277/250000)⟩, ⟨134, true, (70293/100000)⟩, ⟨124, true, (70293/100000)⟩, ⟨249, true, (17437/40000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨235, false, (640149/1000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 33, 34, 36, 39, 41, 43, 46, 47, 50, 51, 52, 56, 57, 61, 63, 64, 68, 69, 70, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 78, 81, 3, 19, 27, 26], ⟨16, true, (375801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [54, 79, 82, 4, 44, 47, 41], ⟨269, true, (110047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 40, 82, 10, 94, 32, 93], ⟨27, true, (133313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 41, 83, 11, 45, 48], ⟨127, true, (51769/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,5, true⟩, [55, 77, 8, 85, 94, 29], ⟨56, true, (62001/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,7, true⟩, [56, 78, 9, 86, 33, 93, 37], ⟨67, true, (155559/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 1,9, true⟩, [57, 79, 10, 87, 28, 80, 43], ⟨169, true, (159457/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [23, 79, 43, 87, 26, 6], ⟨17, true, (132023/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (132023/1000000)⟩, ⟨169, true, (159457/1000000)⟩, ⟨67, true, (155559/1000000)⟩, ⟨56, true, (62001/250000)⟩, ⟨127, true, (51769/500000)⟩, ⟨27, true, (133313/1000000)⟩, ⟨269, true, (110047/500000)⟩, ⟨16, true, (375801/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [24, 80, 44, 88, 49, 63, 42], ⟨247, false, (558911/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [25, 81, 45, 89, 26, 90], ⟨357, false, (7/16)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [26, 82, 46, 90, 54, 25], ⟨147, true, (159157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [27, 83, 47, 91, 93, 23], ⟨157, true, (150531/1000000)⟩⟩, ⟨.polynomial 43, [19, 84], ⟨124, true, (22053/31250)⟩⟩, ⟨.polynomial 44, [20, 85], ⟨134, true, (22053/31250)⟩⟩, ⟨.polynomial 1, [11, 101, 98], ⟨29, true, (319313/1000000)⟩⟩, ⟨.polynomial 45, [48, 7, 4], ⟨14, true, (304/625)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (304/625)⟩, ⟨29, true, (319313/1000000)⟩, ⟨134, true, (22053/31250)⟩, ⟨124, true, (22053/31250)⟩, ⟨157, true, (150531/1000000)⟩, ⟨147, true, (159157/1000000)⟩, ⟨357, false, (7/16)⟩, ⟨247, false, (558911/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 77, [49, 103, 21], ⟨49, true, (488739/1000000)⟩⟩, ⟨.polynomial 46, [105, 9, 5], ⟨15, true, (187777/500000)⟩⟩, ⟨.polynomial 78, [13, 49, 91], ⟨58, true, (531623/1000000)⟩⟩, ⟨.polynomial 47, [107, 106, 30], ⟨59, true, (81773/250000)⟩⟩, ⟨.polynomial 48, [12, 14, 92], ⟨16, true, (190291/500000)⟩⟩, ⟨.polynomial 79, [106, 19, 35], ⟨249, true, (5623/12500)⟩⟩, ⟨.polynomial 80, [57, 18, 10], ⟨125, true, (22943/50000)⟩⟩, ⟨.polynomial 81, [19, 32, 95], ⟨126, true, (50739/125000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (50739/125000)⟩, ⟨125, true, (22943/50000)⟩, ⟨249, true, (5623/12500)⟩, ⟨16, true, (190291/500000)⟩, ⟨59, true, (81773/250000)⟩, ⟨58, true, (531623/1000000)⟩, ⟨15, true, (187777/500000)⟩, ⟨49, true, (488739/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 82, [20, 108, 95], ⟨129, true, (144769/500000)⟩⟩, ⟨.polynomial 2, [28, 106, 103], ⟨345, true, (287717/1000000)⟩⟩, ⟨.polynomial 49, [107, 30, 99], ⟨358, true, (78649/250000)⟩⟩, ⟨.polynomial 83, [119, 47, 57, 113, 94], ⟨234, true, (7881/62500)⟩⟩, ⟨.polynomial 52, [120, 14, 47, 0, 93], ⟨123, true, (145751/1000000)⟩⟩, ⟨.polynomial 8, [121, 2, 119, 115, 86], ⟨38, true, (65347/500000)⟩⟩, ⟨.polynomial 8, [122, 3, 120, 116, 93], ⟨235, true, (90147/500000)⟩⟩, ⟨.polynomial 53, [50, 4, 1, 113, 60], ⟨138, true, (222103/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (222103/1000000)⟩, ⟨235, true, (90147/500000)⟩, ⟨38, true, (65347/500000)⟩, ⟨123, true, (145751/1000000)⟩, ⟨234, true, (7881/62500)⟩, ⟨358, true, (78649/250000)⟩, ⟨345, true, (287717/1000000)⟩, ⟨129, true, (144769/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨138, true, (222103/1000000)⟩, ⟨235, true, (90147/500000)⟩, ⟨123, true, (145751/1000000)⟩, ⟨234, true, (7881/62500)⟩, ⟨358, true, (78649/250000)⟩, ⟨345, true, (287717/1000000)⟩, ⟨129, true, (144769/500000)⟩, ⟨126, true, (50739/125000)⟩, ⟨125, true, (22943/50000)⟩, ⟨249, true, (5623/12500)⟩, ⟨16, true, (190291/500000)⟩, ⟨59, true, (81773/250000)⟩, ⟨58, true, (531623/1000000)⟩, ⟨15, true, (187777/500000)⟩, ⟨49, true, (488739/1000000)⟩, ⟨14, true, (304/625)⟩, ⟨29, true, (319313/1000000)⟩, ⟨134, true, (22053/31250)⟩, ⟨124, true, (22053/31250)⟩, ⟨157, true, (150531/1000000)⟩, ⟨147, true, (159157/1000000)⟩, ⟨357, false, (7/16)⟩, ⟨247, false, (558911/1000000)⟩, ⟨169, true, (159457/1000000)⟩, ⟨27, true, (133313/1000000)⟩, ⟨567, true, (158949/1000000)⟩, ⟨37, false, (487391/1000000)⟩, ⟨256, false, (167083/500000)⟩, ⟨368, true, (32149/250000)⟩, ⟨236, true, (112243/1000000)⟩, ⟨267, true, (104687/500000)⟩, ⟨247, true, (12997/31250)⟩, ⟨579, true, (35273/250000)⟩, ⟨457, true, (41403/250000)⟩, ⟨136, false, (512029/1000000)⟩, ⟨135, false, (356811/500000)⟩, ⟨145, false, (29707/100000)⟩, ⟨13, true, (351079/1000000)⟩, ⟨28, true, (158997/1000000)⟩, ⟨139, true, (78499/250000)⟩, ⟨136, true, (46903/125000)⟩, ⟨245, true, (40213/125000)⟩, ⟨24, true, (226837/500000)⟩, ⟨359, true, (10559/40000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 32, 33, 34, 36, 38, 41, 42, 43, 45, 48, 49, 50, 51, 53, 54, 55, 56, 62, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 84, [1, 39, 2, 43, 35], ⟨239, true, (33311/250000)⟩⟩, ⟨.polynomial 11, [16, 82, 86, 19, 66], ⟨146, true, (44369/250000)⟩⟩, ⟨.polynomial 85, [87, 11, 16, 83, 67], ⟨469, true, (139733/1000000)⟩⟩, ⟨.polynomial 12, [6, 1, 84, 20, 55], ⟨346, true, (103343/1000000)⟩⟩, ⟨.polynomial 54, [90, 79, 17, 9, 39], ⟨45, true, (144547/500000)⟩⟩, ⟨.polynomial 14, [91, 74, 17, 82, 53], ⟨56, true, (125121/500000)⟩⟩, ⟨.polynomial 57, [47, 76, 14, 79, 42], ⟨259, true, (244361/1000000)⟩⟩, ⟨.polynomial 58, [12, 77, 85, 80, 43], ⟨359, true, (54643/200000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (54643/200000)⟩, ⟨259, true, (244361/1000000)⟩, ⟨56, true, (125121/500000)⟩, ⟨45, true, (144547/500000)⟩, ⟨346, true, (103343/1000000)⟩, ⟨469, true, (139733/1000000)⟩, ⟨146, true, (44369/250000)⟩, ⟨239, true, (33311/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [45, 76, 18, 84, 42], ⟨17, true, (132891/1000000)⟩⟩, ⟨.polynomial 60, [11, 29, 27, 85, 58], ⟨127, true, (26689/250000)⟩⟩, ⟨.polynomial 61, [27, 80, 49, 85, 45], ⟨149, true, (165863/1000000)⟩⟩, ⟨.polynomial 15, [28, 79, 87, 9, 45], ⟨147, true, (16041/100000)⟩⟩, ⟨.polynomial 62, [12, 82, 51, 83, 47], ⟨189, true, (87769/500000)⟩⟩, ⟨.polynomial 18, [53, 97, 81, 99, 89, 7, 68], ⟨367, true, (193557/1000000)⟩⟩, ⟨.polynomial 63, [51, 95, 54, 56, 24, 17, 66], ⟨36, true, (147291/500000)⟩⟩, ⟨.polynomial 64, [52, 46, 91, 57, 6, 18, 67], ⟨37, true, (240677/1000000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (240677/1000000)⟩, ⟨36, true, (147291/500000)⟩, ⟨367, true, (193557/1000000)⟩, ⟨189, true, (87769/500000)⟩, ⟨147, true, (16041/100000)⟩, ⟨149, true, (165863/1000000)⟩, ⟨127, true, (26689/250000)⟩, ⟨17, true, (132891/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [11, 96, 89, 40, 27, 47, 72], ⟨257, true, (43951/200000)⟩⟩, ⟨.polynomial 20, [64, 67, 59, 94, 102, 18, 103], ⟨246, false, (52599/250000)⟩⟩, ⟨.polynomial 20, [60, 95, 99, 104, 103, 19, 68], ⟨26, true, (136589/500000)⟩⟩, ⟨.polynomial 86, [26, 11, 42, 20, 25, 96, 54], ⟨269, true, (9337/40000)⟩⟩, ⟨.polynomial 67, [15, 96, 53, 57, 104, 37, 55], ⟨47, true, (211117/1000000)⟩⟩, ⟨.polynomial 68, [15, 97, 46, 58, 105, 61, 56], ⟨67, true, (159709/1000000)⟩⟩, ⟨.polynomial 87, [92, 18, 11, 99, 95, 62, 58], ⟨369, true, (201743/1000000)⟩⟩, ⟨.polynomial 22, [24, 21, 100, 41, 52, 98, 72], ⟨256, true, (34997/250000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (34997/250000)⟩, ⟨369, true, (201743/1000000)⟩, ⟨67, true, (159709/1000000)⟩, ⟨47, true, (211117/1000000)⟩, ⟨269, true, (9337/40000)⟩, ⟨26, true, (136589/500000)⟩, ⟨246, false, (52599/250000)⟩, ⟨257, true, (43951/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 88, [111, 93, 106, 18, 62, 101, 51], ⟨38, true, (5591/40000)⟩⟩, ⟨.polynomial 25, [111, 91, 109, 53, 9, 94, 46], ⟨68, true, (101427/500000)⟩⟩, ⟨.polynomial 26, [113, 58, 27, 109, 112, 106, 90], ⟨379, true, (2026/15625)⟩⟩, ⟨.polynomial 70, [32, 94, 102, 0, 44, 59, 62], ⟨479, true, (12971/62500)⟩⟩, ⟨.polynomial 28, [9, 113, 109], ⟨24, true, (229589/500000)⟩⟩, ⟨.polynomial 29, [14, 114, 25], ⟨34, true, (19637/40000)⟩⟩, ⟨.polynomial 71, [56, 114, 51], ⟨35, false, (831891/1000000)⟩⟩, ⟨.polynomial 89, [15, 114, 4], ⟨39, true, (463341/1000000)⟩⟩]
def state27 : List Endpoint := [⟨39, true, (463341/1000000)⟩, ⟨35, false, (831891/1000000)⟩, ⟨34, true, (19637/40000)⟩, ⟨24, true, (229589/500000)⟩, ⟨479, true, (12971/62500)⟩, ⟨379, true, (2026/15625)⟩, ⟨68, true, (101427/500000)⟩, ⟨38, true, (5591/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨39, true, (463341/1000000)⟩, ⟨35, false, (831891/1000000)⟩, ⟨34, true, (19637/40000)⟩, ⟨24, true, (229589/500000)⟩, ⟨479, true, (12971/62500)⟩, ⟨379, true, (2026/15625)⟩, ⟨68, true, (101427/500000)⟩, ⟨38, true, (5591/40000)⟩, ⟨256, true, (34997/250000)⟩, ⟨369, true, (201743/1000000)⟩, ⟨67, true, (159709/1000000)⟩, ⟨47, true, (211117/1000000)⟩, ⟨269, true, (9337/40000)⟩, ⟨26, true, (136589/500000)⟩, ⟨246, false, (52599/250000)⟩, ⟨257, true, (43951/200000)⟩, ⟨36, true, (147291/500000)⟩, ⟨367, true, (193557/1000000)⟩, ⟨189, true, (87769/500000)⟩, ⟨147, true, (16041/100000)⟩, ⟨149, true, (165863/1000000)⟩, ⟨127, true, (26689/250000)⟩, ⟨17, true, (132891/1000000)⟩, ⟨259, true, (244361/1000000)⟩, ⟨56, true, (125121/500000)⟩, ⟨45, true, (144547/500000)⟩, ⟨346, true, (103343/1000000)⟩, ⟨469, true, (139733/1000000)⟩, ⟨239, true, (33311/250000)⟩, ⟨138, true, (222103/1000000)⟩, ⟨235, true, (90147/500000)⟩, ⟨123, true, (145751/1000000)⟩, ⟨234, true, (7881/62500)⟩, ⟨358, true, (78649/250000)⟩, ⟨59, true, (81773/250000)⟩, ⟨29, true, (319313/1000000)⟩, ⟨134, true, (22053/31250)⟩, ⟨124, true, (22053/31250)⟩, ⟨157, true, (150531/1000000)⟩, ⟨247, false, (558911/1000000)⟩, ⟨27, true, (133313/1000000)⟩, ⟨267, true, (104687/500000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨129, false, (59986428021/125000000000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 43, 48, 49, 50, 51, 54, 56, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [11, 22, 19], ⟨14, true, (252209/500000)⟩⟩, ⟨.polynomial 72, [84, 7, 71], ⟨48, true, (194427/500000)⟩⟩, ⟨.polynomial 73, [13, 83, 6], ⟨49, true, (511653/1000000)⟩⟩, ⟨.polynomial 31, [85, 25, 41], ⟨15, true, (188211/500000)⟩⟩, ⟨.polynomial 32, [28, 10, 71], ⟨58, true, (34131/62500)⟩⟩, ⟨.polynomial 34, [84, 13, 77], ⟨245, true, (81497/250000)⟩⟩, ⟨.polynomial 90, [85, 18, 33], ⟨249, true, (233079/500000)⟩⟩, ⟨.polynomial 74, [28, 48, 73], ⟨126, true, (40913/100000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (40913/100000)⟩, ⟨249, true, (233079/500000)⟩, ⟨245, true, (81497/250000)⟩, ⟨58, true, (34131/62500)⟩, ⟨15, true, (188211/500000)⟩, ⟨49, true, (511653/1000000)⟩, ⟨48, true, (194427/500000)⟩, ⟨14, true, (252209/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [34, 83, 80], ⟨345, true, (289343/1000000)⟩⟩, ⟨.polynomial 36, [83, 26, 75], ⟨136, true, (379557/1000000)⟩⟩, ⟨.polynomial 37, [84, 15, 75], ⟨139, true, (19729/62500)⟩⟩, ⟨.polynomial 75, [14, 66], ⟨28, true, (80463/500000)⟩⟩, ⟨.polynomial 76, [10, 75], ⟨248, true, (9463/62500)⟩⟩, ⟨.polynomial 39, [9], ⟨13, true, (188211/500000)⟩⟩, ⟨.polynomial 40, [50], ⟨145, false, (9197/31250)⟩⟩, ⟨.polynomial 41, [6], ⟨135, false, (710657/1000000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (710657/1000000)⟩, ⟨145, false, (9197/31250)⟩, ⟨13, true, (188211/500000)⟩, ⟨248, true, (9463/62500)⟩, ⟨28, true, (80463/500000)⟩, ⟨139, true, (19729/62500)⟩, ⟨136, true, (379557/1000000)⟩, ⟨345, true, (289343/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [79, 95, 99, 29, 2, 47, 63], ⟨136, false, (253283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [80, 96, 100, 30, 16, 54], ⟨146, true, (180159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [81, 97, 101, 31, 15, 11], ⟨469, true, (72787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [82, 98, 102, 32, 53, 42, 90], ⟨569, true, (30077/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 98, 101, 60, 45, 14, 91], ⟨457, true, (42221/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 47, 104, 37, 17, 97, 94], ⟨156, true, (247959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,2, false⟩, [76, 26, 103, 33, 25, 57], ⟨27, true, (138023/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 61, 45, 105, 26, 17, 60], ⟨247, true, (16847/40000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (16847/40000)⟩, ⟨27, true, (138023/1000000)⟩, ⟨156, true, (247959/1000000)⟩, ⟨457, true, (42221/250000)⟩, ⟨569, true, (30077/200000)⟩, ⟨469, true, (72787/500000)⟩, ⟨146, true, (180159/1000000)⟩, ⟨136, false, (253283/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 62, 46, 106, 37, 32, 16], ⟨267, true, (27187/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 63, 47, 107, 27, 16, 61], ⟨347, true, (408091/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [79, 64, 48, 108, 33, 59, 55], ⟨378, true, (192883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [80, 65, 49, 109, 110, 99, 9], ⟨467, true, (13367/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 95, 34, 52, 113, 58, 108], ⟨236, true, (113717/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [71, 95, 39, 51, 26, 49, 10], ⟨479, true, (211893/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [72, 96, 40, 52, 64, 98, 10], ⟨579, true, (72643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [82, 103, 39, 110, 111, 108, 64], ⟨368, true, (64711/500000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (64711/500000)⟩, ⟨579, true, (72643/500000)⟩, ⟨479, true, (211893/1000000)⟩, ⟨236, true, (113717/1000000)⟩, ⟨467, true, (13367/125000)⟩, ⟨378, true, (192883/1000000)⟩, ⟨347, true, (408091/1000000)⟩, ⟨267, true, (27187/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [82, 14, 24, 111, 82], ⟨126, false, (144613/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [83, 15, 25, 112, 65, 69], ⟨346, true, (103741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [73, 6, 9, 113, 85, 49], ⟨256, false, (326843/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [2, 101, 10, 56, 120, 93, 78], ⟨37, false, (30339/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [85, 101, 114, 57, 44, 14, 16], ⟨567, true, (6529/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [85, 109, 112, 3, 23, 36, 33], ⟨16, true, (202553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [86, 110, 113, 4, 66, 31, 61], ⟨269, true, (235629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [86, 58, 113, 13, 70, 76], ⟨127, true, (4279/40000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (4279/40000)⟩, ⟨269, true, (235629/1000000)⟩, ⟨16, true, (202553/500000)⟩, ⟨567, true, (6529/40000)⟩, ⟨37, false, (30339/62500)⟩, ⟨256, false, (326843/1000000)⟩, ⟨346, true, (103741/1000000)⟩, ⟨126, false, (144613/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (4279/40000)⟩, ⟨269, true, (235629/1000000)⟩, ⟨16, true, (202553/500000)⟩, ⟨567, true, (6529/40000)⟩, ⟨37, false, (30339/62500)⟩, ⟨256, false, (326843/1000000)⟩, ⟨346, true, (103741/1000000)⟩, ⟨368, true, (64711/500000)⟩, ⟨579, true, (72643/500000)⟩, ⟨479, true, (211893/1000000)⟩, ⟨236, true, (113717/1000000)⟩, ⟨467, true, (13367/125000)⟩, ⟨378, true, (192883/1000000)⟩, ⟨347, true, (408091/1000000)⟩, ⟨267, true, (27187/125000)⟩, ⟨247, true, (16847/40000)⟩, ⟨27, true, (138023/1000000)⟩, ⟨156, true, (247959/1000000)⟩, ⟨457, true, (42221/250000)⟩, ⟨469, true, (72787/500000)⟩, ⟨146, true, (180159/1000000)⟩, ⟨136, false, (253283/500000)⟩, ⟨135, false, (710657/1000000)⟩, ⟨145, false, (9197/31250)⟩, ⟨13, true, (188211/500000)⟩, ⟨248, true, (9463/62500)⟩, ⟨28, true, (80463/500000)⟩, ⟨139, true, (19729/62500)⟩, ⟨136, true, (379557/1000000)⟩, ⟨245, true, (81497/250000)⟩, ⟨58, true, (34131/62500)⟩, ⟨39, true, (463341/1000000)⟩, ⟨35, false, (831891/1000000)⟩, ⟨34, true, (19637/40000)⟩, ⟨24, true, (229589/500000)⟩, ⟨379, true, (2026/15625)⟩, ⟨68, true, (101427/500000)⟩, ⟨38, true, (5591/40000)⟩, ⟨369, true, (201743/1000000)⟩, ⟨47, true, (211117/1000000)⟩, ⟨246, false, (52599/250000)⟩, ⟨257, true, (43951/200000)⟩, ⟨36, true, (147291/500000)⟩, ⟨367, true, (193557/1000000)⟩, ⟨189, true, (87769/500000)⟩, ⟨147, true, (16041/100000)⟩, ⟨234, true, (7881/62500)⟩, ⟨134, true, (22053/31250)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 40, 41, 42, 43, 45, 46, 47, 49, 51, 54, 55, 56, 57, 58, 59, 72, 76, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [53, 45, 79, 13, 54, 23], ⟨457, false, (309413/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,5, true⟩, [53, 73, 8, 81, 90, 31], ⟨56, true, (126743/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 1,9, true⟩, [54, 74, 9, 82, 29, 75, 46], ⟨169, true, (40349/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [24, 74, 46, 82, 36, 64, 91], ⟨47, false, (347341/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [25, 75, 47, 83, 28, 6], ⟨17, true, (3587/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [26, 76, 48, 84, 51, 60, 45], ⟨247, false, (110879/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [27, 77, 49, 85, 28, 86], ⟨357, false, (216323/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [28, 78, 50, 86, 54, 27], ⟨147, true, (162633/1000000)⟩⟩]
def state33 : List Endpoint := [⟨147, true, (162633/1000000)⟩, ⟨357, false, (216323/500000)⟩, ⟨247, false, (110879/200000)⟩, ⟨17, true, (3587/25000)⟩, ⟨47, false, (347341/1000000)⟩, ⟨169, true, (40349/250000)⟩, ⟨56, true, (126743/500000)⟩, ⟨457, false, (309413/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [29, 79, 51, 87, 89, 25], ⟨157, true, (38231/250000)⟩⟩, ⟨.polynomial 43, [20, 80], ⟨124, true, (353393/500000)⟩⟩, ⟨.polynomial 44, [21, 81], ⟨134, true, (353393/500000)⟩⟩, ⟨.polynomial 1, [27, 97, 94], ⟨29, true, (324023/1000000)⟩⟩, ⟨.polynomial 45, [51, 7, 4], ⟨14, true, (51723/100000)⟩⟩, ⟨.polynomial 77, [52, 99, 22], ⟨49, true, (51601/100000)⟩⟩, ⟨.polynomial 46, [101, 9, 5], ⟨15, true, (97351/250000)⟩⟩, ⟨.polynomial 78, [13, 51, 87], ⟨58, true, (27467/50000)⟩⟩]
def state34 : List Endpoint := [⟨58, true, (27467/50000)⟩, ⟨15, true, (97351/250000)⟩, ⟨49, true, (51601/100000)⟩, ⟨14, true, (51723/100000)⟩, ⟨29, true, (324023/1000000)⟩, ⟨134, true, (353393/500000)⟩, ⟨124, true, (353393/500000)⟩, ⟨157, true, (38231/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [103, 102, 24], ⟨59, true, (165643/500000)⟩⟩, ⟨.polynomial 79, [101, 18, 36], ⟨249, true, (474203/1000000)⟩⟩, ⟨.polynomial 80, [59, 18, 9], ⟨125, true, (239827/500000)⟩⟩, ⟨.polynomial 81, [19, 33, 90], ⟨126, true, (417471/1000000)⟩⟩, ⟨.polynomial 82, [20, 103, 90], ⟨129, true, (11719/40000)⟩⟩, ⟨.polynomial 2, [27, 101, 98], ⟨345, true, (289741/1000000)⟩⟩, ⟨.polynomial 49, [102, 29, 94], ⟨358, true, (157711/500000)⟩⟩, ⟨.polynomial 50, [26, 95, 92], ⟨578, true, (13969/40000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (13969/40000)⟩, ⟨358, true, (157711/500000)⟩, ⟨345, true, (289741/1000000)⟩, ⟨129, true, (11719/40000)⟩, ⟨126, true, (417471/1000000)⟩, ⟨125, true, (239827/500000)⟩, ⟨249, true, (474203/1000000)⟩, ⟨59, true, (165643/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 91, [58, 110, 12, 63, 83], ⟨27, true, (139269/1000000)⟩⟩, ⟨.polynomial 83, [115, 50, 59, 110, 91], ⟨234, true, (32063/250000)⟩⟩, ⟨.polynomial 8, [116, 3, 115, 111, 88], ⟨235, true, (9023/50000)⟩⟩, ⟨.polynomial 92, [117, 55, 51, 37, 76], ⟨123, true, (18933/125000)⟩⟩, ⟨.polynomial 93, [118, 66, 59, 38, 77], ⟨239, true, (138563/1000000)⟩⟩, ⟨.polynomial 53, [53, 6, 66, 110, 61], ⟨138, true, (241019/1000000)⟩⟩, ⟨.polynomial 11, [17, 114, 118, 20, 98], ⟨146, true, (182229/1000000)⟩⟩, ⟨.polynomial 85, [119, 13, 17, 115, 99], ⟨469, true, (7371/50000)⟩⟩]
def state36 : List Endpoint := [⟨469, true, (7371/50000)⟩, ⟨146, true, (182229/1000000)⟩, ⟨138, true, (241019/1000000)⟩, ⟨239, true, (138563/1000000)⟩, ⟨123, true, (18933/125000)⟩, ⟨235, true, (9023/50000)⟩, ⟨234, true, (32063/250000)⟩, ⟨27, true, (139269/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [6, 1, 116, 21, 87], ⟨346, true, (26157/250000)⟩⟩, ⟨.polynomial 54, [122, 111, 18, 11, 55], ⟨45, true, (37127/125000)⟩⟩, ⟨.polynomial 55, [123, 51, 19, 114, 56], ⟨56, true, (255079/1000000)⟩⟩, ⟨.polynomial 57, [64, 108, 16, 111, 58], ⟨259, true, (127291/500000)⟩⟩, ⟨.polynomial 58, [14, 109, 117, 112, 59], ⟨359, true, (138211/500000)⟩⟩, ⟨.polynomial 60, [9, 29, 27, 116, 90], ⟨127, true, (108603/1000000)⟩⟩, ⟨.polynomial 61, [27, 111, 65, 116, 60], ⟨149, true, (41773/250000)⟩⟩, ⟨.polynomial 15, [28, 110, 118, 8, 60], ⟨147, true, (163213/1000000)⟩⟩]
def state37 : List Endpoint := [⟨147, true, (163213/1000000)⟩, ⟨149, true, (41773/250000)⟩, ⟨127, true, (108603/1000000)⟩, ⟨359, true, (138211/500000)⟩, ⟨259, true, (127291/500000)⟩, ⟨56, true, (255079/1000000)⟩, ⟨45, true, (37127/125000)⟩, ⟨346, true, (26157/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨147, true, (163213/1000000)⟩, ⟨149, true, (41773/250000)⟩, ⟨127, true, (108603/1000000)⟩, ⟨359, true, (138211/500000)⟩, ⟨259, true, (127291/500000)⟩, ⟨56, true, (255079/1000000)⟩, ⟨45, true, (37127/125000)⟩, ⟨346, true, (26157/250000)⟩, ⟨469, true, (7371/50000)⟩, ⟨146, true, (182229/1000000)⟩, ⟨138, true, (241019/1000000)⟩, ⟨239, true, (138563/1000000)⟩, ⟨123, true, (18933/125000)⟩, ⟨235, true, (9023/50000)⟩, ⟨234, true, (32063/250000)⟩, ⟨27, true, (139269/1000000)⟩, ⟨578, true, (13969/40000)⟩, ⟨358, true, (157711/500000)⟩, ⟨345, true, (289741/1000000)⟩, ⟨129, true, (11719/40000)⟩, ⟨126, true, (417471/1000000)⟩, ⟨59, true, (165643/500000)⟩, ⟨58, true, (27467/50000)⟩, ⟨15, true, (97351/250000)⟩, ⟨14, true, (51723/100000)⟩, ⟨134, true, (353393/500000)⟩, ⟨124, true, (353393/500000)⟩, ⟨157, true, (38231/250000)⟩, ⟨357, false, (216323/500000)⟩, ⟨247, false, (110879/200000)⟩, ⟨17, true, (3587/25000)⟩, ⟨47, false, (347341/1000000)⟩, ⟨169, true, (40349/250000)⟩, ⟨457, false, (309413/1000000)⟩, ⟨16, true, (202553/500000)⟩, ⟨567, true, (6529/40000)⟩, ⟨37, false, (30339/62500)⟩, ⟨256, false, (326843/1000000)⟩, ⟨368, true, (64711/500000)⟩, ⟨579, true, (72643/500000)⟩, ⟨236, true, (113717/1000000)⟩, ⟨378, true, (192883/1000000)⟩, ⟨267, true, (27187/125000)⟩, ⟨247, true, (16847/40000)⟩, ⟨457, true, (42221/250000)⟩, ⟨135, false, (710657/1000000)⟩, ⟨145, false, (9197/31250)⟩, ⟨13, true, (188211/500000)⟩, ⟨28, true, (80463/500000)⟩, ⟨139, true, (19729/62500)⟩, ⟨136, true, (379557/1000000)⟩, ⟨24, true, (229589/500000)⟩, ⟨379, true, (2026/15625)⟩, ⟨36, true, (147291/500000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (16658222891/50000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 36, 37, 39, 42, 43, 44, 45, 47, 48, 50, 52, 54, 55, 58, 62, 63, 64, 66, 67, 68, 74, 75, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [10, 79, 49, 80, 45], ⟨189, true, (179527/1000000)⟩⟩, ⟨.polynomial 94, [42, 40, 53, 17, 29], ⟨789, true, (84717/500000)⟩⟩, ⟨.polynomial 18, [52, 95, 79, 97, 87, 7, 66], ⟨367, true, (195023/1000000)⟩⟩, ⟨.polynomial 95, [21, 37, 87, 56, 90, 97, 62], ⟨56, true, (53183/200000)⟩⟩, ⟨.polynomial 63, [51, 94, 54, 55, 38, 18, 65], ⟨36, true, (19173/62500)⟩⟩, ⟨.polynomial 64, [52, 48, 90, 56, 35, 19, 66], ⟨37, true, (64479/250000)⟩⟩, ⟨.polynomial 65, [12, 95, 88, 21, 27, 49, 71], ⟨257, true, (56437/250000)⟩⟩, ⟨.polynomial 20, [64, 67, 58, 93, 101, 20, 102], ⟨246, false, (104747/500000)⟩⟩]
def state38 : List Endpoint := [⟨246, false, (104747/500000)⟩, ⟨257, true, (56437/250000)⟩, ⟨37, true, (64479/250000)⟩, ⟨36, true, (19173/62500)⟩, ⟨56, true, (53183/200000)⟩, ⟨367, true, (195023/1000000)⟩, ⟨789, true, (84717/500000)⟩, ⟨189, true, (179527/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 20, [59, 94, 98, 103, 102, 21, 68], ⟨26, true, (274449/1000000)⟩⟩, ⟨.polynomial 86, [29, 12, 41, 22, 28, 95, 54], ⟨269, true, (120853/500000)⟩⟩, ⟨.polynomial 67, [16, 95, 54, 57, 103, 35, 55], ⟨47, true, (220817/1000000)⟩⟩, ⟨.polynomial 68, [7, 96, 46, 58, 104, 61, 56], ⟨67, true, (85463/500000)⟩⟩, ⟨.polynomial 69, [105, 22, 28, 59, 34, 97, 57], ⟨78, true, (36051/125000)⟩⟩, ⟨.polynomial 87, [92, 20, 14, 99, 95, 63, 59], ⟨369, true, (205803/1000000)⟩⟩, ⟨.polynomial 22, [27, 23, 100, 40, 54, 98, 73], ⟨256, true, (70737/500000)⟩⟩, ⟨.polynomial 88, [111, 93, 106, 11, 63, 101, 52], ⟨38, true, (29583/200000)⟩⟩]
def state39 : List Endpoint := [⟨38, true, (29583/200000)⟩, ⟨256, true, (70737/500000)⟩, ⟨369, true, (205803/1000000)⟩, ⟨78, true, (36051/125000)⟩, ⟨67, true, (85463/500000)⟩, ⟨47, true, (220817/1000000)⟩, ⟨269, true, (120853/500000)⟩, ⟨26, true, (274449/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [111, 91, 109, 54, 10, 94, 44], ⟨68, true, (209013/1000000)⟩⟩, ⟨.polynomial 26, [113, 56, 30, 109, 112, 106, 90], ⟨379, true, (130287/1000000)⟩⟩, ⟨.polynomial 70, [36, 94, 102, 0, 43, 57, 63], ⟨479, true, (213201/1000000)⟩⟩, ⟨.polynomial 96, [70, 43, 80], ⟨12, true, (124797/1000000)⟩⟩, ⟨.polynomial 28, [11, 114, 110], ⟨24, true, (460449/1000000)⟩⟩, ⟨.polynomial 29, [16, 115, 28], ⟨34, true, (126099/250000)⟩⟩, ⟨.polynomial 71, [58, 115, 50], ⟨35, false, (82507/100000)⟩⟩, ⟨.polynomial 89, [17, 115, 5], ⟨39, true, (481203/1000000)⟩⟩]
def state40 : List Endpoint := [⟨39, true, (481203/1000000)⟩, ⟨35, false, (82507/100000)⟩, ⟨34, true, (126099/250000)⟩, ⟨24, true, (460449/1000000)⟩, ⟨12, true, (124797/1000000)⟩, ⟨479, true, (213201/1000000)⟩, ⟨379, true, (130287/1000000)⟩, ⟨68, true, (209013/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨39, true, (481203/1000000)⟩, ⟨35, false, (82507/100000)⟩, ⟨34, true, (126099/250000)⟩, ⟨24, true, (460449/1000000)⟩, ⟨12, true, (124797/1000000)⟩, ⟨479, true, (213201/1000000)⟩, ⟨379, true, (130287/1000000)⟩, ⟨68, true, (209013/1000000)⟩, ⟨38, true, (29583/200000)⟩, ⟨256, true, (70737/500000)⟩, ⟨369, true, (205803/1000000)⟩, ⟨78, true, (36051/125000)⟩, ⟨67, true, (85463/500000)⟩, ⟨47, true, (220817/1000000)⟩, ⟨269, true, (120853/500000)⟩, ⟨26, true, (274449/1000000)⟩, ⟨246, false, (104747/500000)⟩, ⟨257, true, (56437/250000)⟩, ⟨36, true, (19173/62500)⟩, ⟨56, true, (53183/200000)⟩, ⟨367, true, (195023/1000000)⟩, ⟨789, true, (84717/500000)⟩, ⟨189, true, (179527/1000000)⟩, ⟨147, true, (163213/1000000)⟩, ⟨149, true, (41773/250000)⟩, ⟨127, true, (108603/1000000)⟩, ⟨259, true, (127291/500000)⟩, ⟨45, true, (37127/125000)⟩, ⟨346, true, (26157/250000)⟩, ⟨469, true, (7371/50000)⟩, ⟨138, true, (241019/1000000)⟩, ⟨239, true, (138563/1000000)⟩, ⟨123, true, (18933/125000)⟩, ⟨235, true, (9023/50000)⟩, ⟨234, true, (32063/250000)⟩, ⟨27, true, (139269/1000000)⟩, ⟨358, true, (157711/500000)⟩, ⟨59, true, (165643/500000)⟩, ⟨15, true, (97351/250000)⟩, ⟨134, true, (353393/500000)⟩, ⟨124, true, (353393/500000)⟩, ⟨157, true, (38231/250000)⟩, ⟨247, false, (110879/200000)⟩, ⟨17, true, (3587/25000)⟩, ⟨47, false, (347341/1000000)⟩, ⟨457, false, (309413/1000000)⟩, ⟨267, true, (27187/125000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 45, 47, 49, 50, 51, 53, 54, 55, 57, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [44, 85, 45], ⟨45, false, (281877/500000)⟩⟩, ⟨.polynomial 30, [14, 44, 24], ⟨14, true, (52751/100000)⟩⟩, ⟨.polynomial 72, [88, 9, 75], ⟨48, true, (395013/1000000)⟩⟩, ⟨.polynomial 73, [16, 87, 8], ⟨49, true, (263509/500000)⟩⟩, ⟨.polynomial 32, [23, 11, 75], ⟨58, true, (70991/125000)⟩⟩, ⟨.polynomial 33, [16, 89, 26], ⟨89, true, (275421/500000)⟩⟩, ⟨.polynomial 34, [88, 15, 81], ⟨245, true, (163737/500000)⟩⟩, ⟨.polynomial 90, [89, 21, 36], ⟨249, true, (241063/500000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (241063/500000)⟩, ⟨245, true, (163737/500000)⟩, ⟨89, true, (275421/500000)⟩, ⟨58, true, (70991/125000)⟩, ⟨49, true, (263509/500000)⟩, ⟨48, true, (395013/1000000)⟩, ⟨14, true, (52751/100000)⟩, ⟨45, false, (281877/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [33, 54, 78], ⟨126, true, (419099/1000000)⟩⟩, ⟨.polynomial 35, [37, 87, 84], ⟨345, true, (72657/250000)⟩⟩, ⟨.polynomial 36, [87, 30, 80], ⟨136, true, (381023/1000000)⟩⟩, ⟨.polynomial 37, [88, 17, 80], ⟨139, true, (316287/1000000)⟩⟩, ⟨.polynomial 75, [15, 71], ⟨28, true, (40343/250000)⟩⟩, ⟨.polynomial 76, [10, 80], ⟨248, true, (76903/500000)⟩⟩, ⟨.polynomial 39, [52], ⟨13, true, (97351/250000)⟩⟩, ⟨.polynomial 40, [54], ⟨145, false, (146607/500000)⟩⟩]
def state42 : List Endpoint := [⟨145, false, (146607/500000)⟩, ⟨13, true, (97351/250000)⟩, ⟨248, true, (76903/500000)⟩, ⟨28, true, (40343/250000)⟩, ⟨139, true, (316287/1000000)⟩, ⟨136, true, (381023/1000000)⟩, ⟨345, true, (72657/250000)⟩, ⟨126, true, (419099/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 41, [6], ⟨135, false, (177343/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [84, 99, 103, 32, 2, 49, 69], ⟨136, false, (251891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [85, 100, 104, 33, 16, 58], ⟨146, true, (183759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [86, 101, 105, 34, 15, 11], ⟨469, true, (150239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [87, 102, 106, 35, 57, 46, 94], ⟨569, true, (152531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [85, 102, 105, 56, 48, 14, 95], ⟨457, true, (170547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [86, 103, 106, 57, 41, 31, 1], ⟨567, true, (16641/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [86, 51, 109, 41, 61, 102, 99], ⟨156, true, (62529/250000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (62529/250000)⟩, ⟨567, true, (16641/100000)⟩, ⟨457, true, (170547/1000000)⟩, ⟨569, true, (152531/1000000)⟩, ⟨469, true, (150239/1000000)⟩, ⟨146, true, (183759/1000000)⟩, ⟨136, false, (251891/500000)⟩, ⟨135, false, (177343/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [81, 65, 67, 109, 27, 17, 64], ⟨247, true, (42309/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 66, 68, 110, 40, 34, 16], ⟨267, true, (22083/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 67, 69, 111, 28, 16, 65], ⟨347, true, (206689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [84, 68, 70, 112, 45, 105, 16], ⟨367, true, (195261/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [85, 69, 71, 113, 36, 64, 58], ⟨378, true, (1633/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [86, 70, 72, 114, 115, 104, 10], ⟨467, true, (13439/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 101, 37, 49, 118, 63, 113], ⟨236, true, (57193/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [78, 101, 43, 74, 27, 55, 11], ⟨479, true, (27211/125000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (27211/125000)⟩, ⟨236, true, (57193/500000)⟩, ⟨467, true, (13439/125000)⟩, ⟨378, true, (1633/8000)⟩, ⟨367, true, (195261/1000000)⟩, ⟨347, true, (206689/500000)⟩, ⟨267, true, (22083/100000)⟩, ⟨247, true, (42309/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [79, 102, 44, 75, 69, 104, 11], ⟨579, true, (147609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [88, 108, 42, 115, 116, 113, 69], ⟨368, true, (64779/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [88, 15, 25, 116, 88], ⟨126, false, (143713/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [89, 16, 26, 117, 69, 74], ⟨346, true, (52429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,5, false⟩, [78, 6, 10, 118, 102, 35, 121], ⟨56, false, (491053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [79, 7, 11, 119, 92, 54], ⟨256, false, (323303/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [3, 108, 12, 63, 126, 100, 86], ⟨37, false, (15133/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [92, 114, 117, 3, 24, 37, 77], ⟨16, true, (210177/500000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (210177/500000)⟩, ⟨37, false, (15133/31250)⟩, ⟨256, false, (323303/1000000)⟩, ⟨56, false, (491053/1000000)⟩, ⟨346, true, (52429/500000)⟩, ⟨126, false, (143713/250000)⟩, ⟨368, true, (64779/500000)⟩, ⟨579, true, (147609/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨16, true, (210177/500000)⟩, ⟨37, false, (15133/31250)⟩, ⟨256, false, (323303/1000000)⟩, ⟨56, false, (491053/1000000)⟩, ⟨346, true, (52429/500000)⟩, ⟨368, true, (64779/500000)⟩, ⟨579, true, (147609/1000000)⟩, ⟨479, true, (27211/125000)⟩, ⟨236, true, (57193/500000)⟩, ⟨467, true, (13439/125000)⟩, ⟨378, true, (1633/8000)⟩, ⟨367, true, (195261/1000000)⟩, ⟨347, true, (206689/500000)⟩, ⟨267, true, (22083/100000)⟩, ⟨247, true, (42309/100000)⟩, ⟨156, true, (62529/250000)⟩, ⟨567, true, (16641/100000)⟩, ⟨457, true, (170547/1000000)⟩, ⟨569, true, (152531/1000000)⟩, ⟨469, true, (150239/1000000)⟩, ⟨146, true, (183759/1000000)⟩, ⟨136, false, (251891/500000)⟩, ⟨135, false, (177343/250000)⟩, ⟨145, false, (146607/500000)⟩, ⟨13, true, (97351/250000)⟩, ⟨248, true, (76903/500000)⟩, ⟨28, true, (40343/250000)⟩, ⟨139, true, (316287/1000000)⟩, ⟨249, true, (241063/500000)⟩, ⟨245, true, (163737/500000)⟩, ⟨89, true, (275421/500000)⟩, ⟨58, true, (70991/125000)⟩, ⟨39, true, (481203/1000000)⟩, ⟨35, false, (82507/100000)⟩, ⟨34, true, (126099/250000)⟩, ⟨24, true, (460449/1000000)⟩, ⟨12, true, (124797/1000000)⟩, ⟨379, true, (130287/1000000)⟩, ⟨38, true, (29583/200000)⟩, ⟨369, true, (205803/1000000)⟩, ⟨47, true, (220817/1000000)⟩, ⟨246, false, (104747/500000)⟩, ⟨36, true, (19173/62500)⟩, ⟨56, true, (53183/200000)⟩, ⟨189, true, (179527/1000000)⟩, ⟨147, true, (163213/1000000)⟩, ⟨259, true, (127291/500000)⟩, ⟨239, true, (138563/1000000)⟩, ⟨123, true, (18933/125000)⟩, ⟨234, true, (32063/250000)⟩, ⟨134, true, (353393/500000)⟩, ⟨124, true, (353393/500000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨358, false, (207493/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 40, 41, 42, 43, 44, 46, 48, 50, 53, 56, 58, 59, 62, 63, 66, 71, 72, 74, 79, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [58, 80, 83, 4, 47, 28, 46], ⟨269, true, (30609/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 46, 83, 13, 94, 36, 37], ⟨27, true, (149867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 47, 84, 14, 50, 53], ⟨127, true, (108709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [60, 48, 85, 15, 61, 26], ⟨457, false, (61621/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 1,9, true⟩, [60, 80, 9, 87, 31, 81, 48], ⟨169, true, (16243/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [26, 80, 16, 87, 39, 70, 96], ⟨47, false, (85701/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [27, 81, 17, 88, 30, 6], ⟨17, true, (37371/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [28, 82, 18, 89, 56, 66, 48], ⟨247, false, (138047/250000)⟩⟩]
def state46 : List Endpoint := [⟨247, false, (138047/250000)⟩, ⟨17, true, (37371/250000)⟩, ⟨47, false, (85701/250000)⟩, ⟨169, true, (16243/100000)⟩, ⟨457, false, (61621/200000)⟩, ⟨127, true, (108709/1000000)⟩, ⟨27, true, (149867/1000000)⟩, ⟨269, true, (30609/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [29, 83, 19, 90, 30, 91], ⟨357, false, (430299/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [30, 84, 20, 91, 59, 29], ⟨147, true, (164397/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [31, 85, 21, 92, 94, 25], ⟨157, true, (19271/125000)⟩⟩, ⟨.polynomial 43, [20, 86], ⟨124, true, (353681/500000)⟩⟩, ⟨.polynomial 44, [21, 87], ⟨134, true, (353681/500000)⟩⟩, ⟨.polynomial 45, [53, 6, 3], ⟨14, true, (267349/500000)⟩⟩, ⟨.polynomial 77, [54, 103, 21], ⟨49, true, (106301/200000)⟩⟩, ⟨.polynomial 46, [105, 8, 4], ⟨15, true, (99163/250000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (99163/250000)⟩, ⟨49, true, (106301/200000)⟩, ⟨14, true, (267349/500000)⟩, ⟨134, true, (353681/500000)⟩, ⟨124, true, (353681/500000)⟩, ⟨157, true, (19271/125000)⟩, ⟨147, true, (164397/1000000)⟩, ⟨357, false, (430299/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 47, [106, 105, 22], ⟨59, true, (333609/1000000)⟩⟩, ⟨.polynomial 79, [104, 16, 36], ⟨249, true, (488111/1000000)⟩⟩, ⟨.polynomial 81, [15, 31, 93], ⟨126, true, (422539/1000000)⟩⟩, ⟨.polynomial 82, [16, 105, 93], ⟨129, true, (294709/1000000)⟩⟩, ⟨.polynomial 2, [24, 103, 100], ⟨345, true, (145429/500000)⟩⟩, ⟨.polynomial 49, [104, 26, 97], ⟨358, true, (157779/500000)⟩⟩, ⟨.polynomial 98, [104, 33, 97], ⟨136, true, (381261/1000000)⟩⟩, ⟨.polynomial 50, [39, 99, 96], ⟨578, true, (35241/100000)⟩⟩]
def state48 : List Endpoint := [⟨578, true, (35241/100000)⟩, ⟨136, true, (381261/1000000)⟩, ⟨358, true, (157779/500000)⟩, ⟨345, true, (145429/500000)⟩, ⟨129, true, (294709/1000000)⟩, ⟨126, true, (422539/1000000)⟩, ⟨249, true, (488111/1000000)⟩, ⟨59, true, (333609/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 83, [117, 49, 59, 112, 94], ⟨234, true, (129023/1000000)⟩⟩, ⟨.polynomial 8, [118, 3, 117, 113, 91], ⟨235, true, (180487/1000000)⟩⟩, ⟨.polynomial 92, [119, 3, 50, 34, 79], ⟨123, true, (155139/1000000)⟩⟩, ⟨.polynomial 93, [120, 66, 59, 35, 80], ⟨239, true, (71929/500000)⟩⟩, ⟨.polynomial 53, [52, 6, 66, 112, 61], ⟨138, true, (253811/1000000)⟩⟩, ⟨.polynomial 11, [15, 116, 120, 17, 101], ⟨146, true, (36983/200000)⟩⟩, ⟨.polynomial 85, [121, 12, 15, 117, 102], ⟨469, true, (75899/500000)⟩⟩, ⟨.polynomial 12, [6, 1, 118, 18, 90], ⟨346, true, (52631/500000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (52631/500000)⟩, ⟨469, true, (75899/500000)⟩, ⟨146, true, (36983/200000)⟩, ⟨138, true, (253811/1000000)⟩, ⟨239, true, (71929/500000)⟩, ⟨123, true, (155139/1000000)⟩, ⟨235, true, (180487/1000000)⟩, ⟨234, true, (129023/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [124, 113, 16, 11, 54], ⟨45, true, (301139/1000000)⟩⟩, ⟨.polynomial 58, [12, 110, 117, 112, 56], ⟨359, true, (69451/250000)⟩⟩, ⟨.polynomial 60, [7, 24, 22, 116, 91], ⟨127, true, (21943/200000)⟩⟩, ⟨.polynomial 61, [22, 112, 62, 116, 57], ⟨149, true, (83809/500000)⟩⟩, ⟨.polynomial 15, [23, 111, 118, 6, 57], ⟨147, true, (164717/1000000)⟩⟩, ⟨.polynomial 94, [47, 43, 74, 13, 28], ⟨789, true, (88363/500000)⟩⟩, ⟨.polynomial 18, [15, 128, 113, 130, 120, 81, 100], ⟨367, true, (49257/250000)⟩⟩, ⟨.polynomial 95, [18, 39, 120, 81, 123, 130, 96], ⟨56, true, (274249/1000000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (274249/1000000)⟩, ⟨367, true, (49257/250000)⟩, ⟨789, true, (88363/500000)⟩, ⟨147, true, (164717/1000000)⟩, ⟨149, true, (83809/500000)⟩, ⟨127, true, (21943/200000)⟩, ⟨359, true, (69451/250000)⟩, ⟨45, true, (301139/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨56, true, (274249/1000000)⟩, ⟨367, true, (49257/250000)⟩, ⟨789, true, (88363/500000)⟩, ⟨147, true, (164717/1000000)⟩, ⟨149, true, (83809/500000)⟩, ⟨127, true, (21943/200000)⟩, ⟨359, true, (69451/250000)⟩, ⟨45, true, (301139/1000000)⟩, ⟨346, true, (52631/500000)⟩, ⟨469, true, (75899/500000)⟩, ⟨146, true, (36983/200000)⟩, ⟨138, true, (253811/1000000)⟩, ⟨239, true, (71929/500000)⟩, ⟨123, true, (155139/1000000)⟩, ⟨235, true, (180487/1000000)⟩, ⟨234, true, (129023/1000000)⟩, ⟨578, true, (35241/100000)⟩, ⟨136, true, (381261/1000000)⟩, ⟨358, true, (157779/500000)⟩, ⟨129, true, (294709/1000000)⟩, ⟨126, true, (422539/1000000)⟩, ⟨249, true, (488111/1000000)⟩, ⟨59, true, (333609/1000000)⟩, ⟨15, true, (99163/250000)⟩, ⟨14, true, (267349/500000)⟩, ⟨134, true, (353681/500000)⟩, ⟨124, true, (353681/500000)⟩, ⟨157, true, (19271/125000)⟩, ⟨357, false, (430299/1000000)⟩, ⟨247, false, (138047/250000)⟩, ⟨17, true, (37371/250000)⟩, ⟨47, false, (85701/250000)⟩, ⟨169, true, (16243/100000)⟩, ⟨457, false, (61621/200000)⟩, ⟨27, true, (149867/1000000)⟩, ⟨16, true, (210177/500000)⟩, ⟨37, false, (15133/31250)⟩, ⟨256, false, (323303/1000000)⟩, ⟨56, false, (491053/1000000)⟩, ⟨368, true, (64779/500000)⟩, ⟨479, true, (27211/125000)⟩, ⟨236, true, (57193/500000)⟩, ⟨267, true, (22083/100000)⟩, ⟨247, true, (42309/100000)⟩, ⟨567, true, (16641/100000)⟩, ⟨457, true, (170547/1000000)⟩, ⟨569, true, (152531/1000000)⟩, ⟨135, false, (177343/250000)⟩, ⟨13, true, (97351/250000)⟩, ⟨28, true, (40343/250000)⟩, ⟨245, true, (163737/500000)⟩, ⟨89, true, (275421/500000)⟩, ⟨58, true, (70991/125000)⟩, ⟨39, true, (481203/1000000)⟩, ⟨24, true, (460449/1000000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 47, 48, 53, 54, 56, 57, 58, 62, 64, 66, 69, 70, 71, 72, 75, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 99, [50, 91, 81, 34, 21, 92, 31], ⟨259, true, (261919/1000000)⟩⟩, ⟨.polynomial 63, [49, 90, 18, 55, 36, 16, 62], ⟨36, true, (6247/20000)⟩⟩, ⟨.polynomial 64, [50, 45, 86, 56, 32, 17, 63], ⟨37, true, (266391/1000000)⟩⟩, ⟨.polynomial 65, [10, 91, 84, 37, 25, 46, 68], ⟨257, true, (229491/1000000)⟩⟩, ⟨.polynomial 20, [62, 64, 58, 89, 97, 18, 98], ⟨246, false, (26161/125000)⟩⟩, ⟨.polynomial 20, [59, 90, 94, 99, 98, 19, 65], ⟨26, true, (13737/50000)⟩⟩, ⟨.polynomial 86, [26, 12, 38, 20, 25, 91, 53], ⟨269, true, (122719/500000)⟩⟩, ⟨.polynomial 67, [14, 91, 52, 55, 99, 32, 54], ⟨47, true, (56459/250000)⟩⟩]
def state51 : List Endpoint := [⟨47, true, (56459/250000)⟩, ⟨269, true, (122719/500000)⟩, ⟨26, true, (13737/50000)⟩, ⟨246, false, (26161/125000)⟩, ⟨257, true, (229491/1000000)⟩, ⟨37, true, (266391/1000000)⟩, ⟨36, true, (6247/20000)⟩, ⟨259, true, (261919/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [8, 92, 52, 56, 100, 25, 55], ⟨67, true, (22161/125000)⟩⟩, ⟨.polynomial 69, [101, 20, 25, 57, 61, 93, 56], ⟨78, true, (4706/15625)⟩⟩, ⟨.polynomial 22, [24, 20, 95, 36, 51, 93, 69], ⟨256, true, (71131/500000)⟩⟩, ⟨.polynomial 88, [106, 89, 101, 11, 60, 96, 48], ⟨38, true, (7603/50000)⟩⟩, ⟨.polynomial 100, [0, 58, 63, 97, 65, 90, 50], ⟨389, true, (24269/100000)⟩⟩, ⟨.polynomial 25, [107, 88, 105, 52, 10, 91, 41], ⟨68, true, (106007/500000)⟩⟩, ⟨.polynomial 101, [29, 90, 39, 102, 27, 54, 75], ⟨379, true, (130993/1000000)⟩⟩, ⟨.polynomial 96, [69, 39, 76], ⟨12, true, (8971/62500)⟩⟩]
def state52 : List Endpoint := [⟨12, true, (8971/62500)⟩, ⟨379, true, (130993/1000000)⟩, ⟨68, true, (106007/500000)⟩, ⟨389, true, (24269/100000)⟩, ⟨38, true, (7603/50000)⟩, ⟨256, true, (71131/500000)⟩, ⟨78, true, (4706/15625)⟩, ⟨67, true, (22161/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [10, 109, 105], ⟨24, true, (23037/50000)⟩⟩, ⟨.polynomial 29, [15, 110, 25], ⟨34, true, (127653/250000)⟩⟩, ⟨.polynomial 71, [54, 110, 46], ⟨35, false, (164311/200000)⟩⟩, ⟨.polynomial 89, [16, 110, 4], ⟨39, true, (30649/62500)⟩⟩, ⟨.polynomial 97, [51, 112, 53], ⟨45, false, (557909/1000000)⟩⟩, ⟨.polynomial 30, [13, 51, 24], ⟨14, true, (540037/1000000)⟩⟩, ⟨.polynomial 72, [115, 8, 102], ⟨48, true, (199007/500000)⟩⟩, ⟨.polynomial 73, [15, 114, 63], ⟨49, true, (134131/250000)⟩⟩]
def state53 : List Endpoint := [⟨49, true, (134131/250000)⟩, ⟨48, true, (199007/500000)⟩, ⟨14, true, (540037/1000000)⟩, ⟨45, false, (557909/1000000)⟩, ⟨39, true, (30649/62500)⟩, ⟨35, false, (164311/200000)⟩, ⟨34, true, (127653/250000)⟩, ⟨24, true, (23037/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 32, [24, 10, 102], ⟨58, true, (579263/1000000)⟩⟩, ⟨.polynomial 33, [15, 116, 27], ⟨89, true, (57091/100000)⟩⟩, ⟨.polynomial 34, [115, 15, 108], ⟨245, true, (164131/500000)⟩⟩, ⟨.polynomial 90, [116, 20, 36], ⟨249, true, (122559/250000)⟩⟩, ⟨.polynomial 74, [33, 70, 105], ⟨126, true, (84709/200000)⟩⟩, ⟨.polynomial 35, [37, 114, 111], ⟨345, true, (145631/500000)⟩⟩, ⟨.polynomial 36, [114, 31, 107], ⟨136, true, (95757/250000)⟩⟩, ⟨.polynomial 37, [115, 16, 107], ⟨139, true, (316993/1000000)⟩⟩]
def state54 : List Endpoint := [⟨139, true, (316993/1000000)⟩, ⟨136, true, (95757/250000)⟩, ⟨345, true, (145631/500000)⟩, ⟨126, true, (84709/200000)⟩, ⟨249, true, (122559/250000)⟩, ⟨245, true, (164131/500000)⟩, ⟨89, true, (57091/100000)⟩, ⟨58, true, (579263/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨139, true, (316993/1000000)⟩, ⟨136, true, (95757/250000)⟩, ⟨345, true, (145631/500000)⟩, ⟨126, true, (84709/200000)⟩, ⟨249, true, (122559/250000)⟩, ⟨245, true, (164131/500000)⟩, ⟨89, true, (57091/100000)⟩, ⟨58, true, (579263/1000000)⟩, ⟨49, true, (134131/250000)⟩, ⟨48, true, (199007/500000)⟩, ⟨14, true, (540037/1000000)⟩, ⟨45, false, (557909/1000000)⟩, ⟨39, true, (30649/62500)⟩, ⟨35, false, (164311/200000)⟩, ⟨34, true, (127653/250000)⟩, ⟨24, true, (23037/50000)⟩, ⟨12, true, (8971/62500)⟩, ⟨379, true, (130993/1000000)⟩, ⟨68, true, (106007/500000)⟩, ⟨389, true, (24269/100000)⟩, ⟨38, true, (7603/50000)⟩, ⟨256, true, (71131/500000)⟩, ⟨67, true, (22161/125000)⟩, ⟨47, true, (56459/250000)⟩, ⟨26, true, (13737/50000)⟩, ⟨246, false, (26161/125000)⟩, ⟨257, true, (229491/1000000)⟩, ⟨36, true, (6247/20000)⟩, ⟨259, true, (261919/1000000)⟩, ⟨56, true, (274249/1000000)⟩, ⟨147, true, (164717/1000000)⟩, ⟨149, true, (83809/500000)⟩, ⟨45, true, (301139/1000000)⟩, ⟨346, true, (52631/500000)⟩, ⟨138, true, (253811/1000000)⟩, ⟨239, true, (71929/500000)⟩, ⟨123, true, (155139/1000000)⟩, ⟨235, true, (180487/1000000)⟩, ⟨234, true, (129023/1000000)⟩, ⟨358, true, (157779/500000)⟩, ⟨59, true, (333609/1000000)⟩, ⟨15, true, (99163/250000)⟩, ⟨134, true, (353681/500000)⟩, ⟨124, true, (353681/500000)⟩, ⟨157, true, (19271/125000)⟩, ⟨357, false, (430299/1000000)⟩, ⟨247, false, (138047/250000)⟩, ⟨17, true, (37371/250000)⟩, ⟨47, false, (85701/250000)⟩, ⟨457, false, (61621/200000)⟩, ⟨27, true, (149867/1000000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨27, false, (339863/1000000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨25, false, (1300209589/2000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 32, 35, 36, 39, 40, 43, 44, 45, 46, 47, 50, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [15, 62], ⟨28, true, (80737/500000)⟩⟩, ⟨.polynomial 76, [10, 71], ⟨248, true, (6199/40000)⟩⟩, ⟨.polynomial 39, [43], ⟨13, true, (99163/250000)⟩⟩, ⟨.polynomial 41, [5], ⟨135, false, (354369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 88, 92, 28, 1, 40, 59], ⟨136, false, (125539/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [75, 89, 93, 29, 37, 10], ⟨456, true, (93703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [76, 90, 94, 30, 16, 49], ⟨146, true, (18571/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [77, 91, 95, 31, 15, 11], ⟨469, true, (152861/1000000)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (152861/1000000)⟩, ⟨146, true, (18571/100000)⟩, ⟨456, true, (93703/1000000)⟩, ⟨136, false, (125539/250000)⟩, ⟨135, false, (354369/500000)⟩, ⟨13, true, (99163/250000)⟩, ⟨248, true, (6199/40000)⟩, ⟨28, true, (80737/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [78, 92, 96, 32, 48, 36, 85], ⟨569, true, (153969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 92, 95, 59, 41, 14, 86], ⟨457, true, (21427/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [77, 93, 96, 60, 39, 31, 1], ⟨567, true, (8447/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 44, 99, 38, 52, 92, 89], ⟨156, true, (125657/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 56, 59, 99, 27, 17, 55], ⟨247, true, (105999/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 57, 60, 100, 37, 34, 16], ⟨267, true, (44471/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 58, 61, 101, 28, 16, 56], ⟨347, true, (20797/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [75, 59, 62, 102, 42, 95, 16], ⟨367, true, (197519/1000000)⟩⟩]
def state56 : List Endpoint := [⟨367, true, (197519/1000000)⟩, ⟨347, true, (20797/50000)⟩, ⟨267, true, (44471/200000)⟩, ⟨247, true, (105999/250000)⟩, ⟨156, true, (125657/500000)⟩, ⟨567, true, (8447/50000)⟩, ⟨457, true, (21427/125000)⟩, ⟨569, true, (153969/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [76, 60, 63, 103, 36, 55, 50], ⟨378, true, (13147/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 61, 64, 104, 105, 11, 10], ⟨467, true, (21601/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 92, 36, 47, 108, 55, 103], ⟨236, true, (1147/10000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [70, 92, 41, 66, 27, 50, 11], ⟨479, true, (110489/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [71, 93, 42, 67, 60, 95, 11], ⟨579, true, (149011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [79, 15, 42, 105, 106, 103, 60], ⟨368, true, (6479/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [79, 15, 25, 106, 60, 64], ⟨346, true, (105383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,5, false⟩, [69, 5, 9, 107, 92, 34, 110], ⟨56, false, (243913/500000)⟩⟩]
def state57 : List Endpoint := [⟨56, false, (243913/500000)⟩, ⟨346, true, (105383/1000000)⟩, ⟨368, true, (6479/50000)⟩, ⟨579, true, (149011/1000000)⟩, ⟨479, true, (110489/500000)⟩, ⟨236, true, (1147/10000)⟩, ⟨467, true, (21601/200000)⟩, ⟨378, true, (13147/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,7, false⟩, [70, 6, 10, 108, 77, 72], ⟨67, false, (142247/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [71, 7, 11, 109, 83, 51], ⟨256, false, (321199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [82, 20, 106, 3, 23, 36, 67], ⟨16, true, (85757/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [83, 21, 107, 4, 62, 31, 55], ⟨269, true, (251463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,7, true⟩, [84, 22, 108, 5, 73, 77], ⟨567, false, (73411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [84, 59, 108, 14, 119, 44, 45], ⟨27, true, (31873/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [25, 103, 14, 109, 44, 93, 118], ⟨47, false, (340437/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [26, 104, 15, 110, 28, 4], ⟨17, true, (19109/125000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (19109/125000)⟩, ⟨47, false, (340437/1000000)⟩, ⟨27, true, (31873/200000)⟩, ⟨567, false, (73411/250000)⟩, ⟨269, true, (251463/1000000)⟩, ⟨16, true, (85757/200000)⟩, ⟨256, false, (321199/1000000)⟩, ⟨67, false, (142247/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨17, true, (19109/125000)⟩, ⟨47, false, (340437/1000000)⟩, ⟨27, true, (31873/200000)⟩, ⟨567, false, (73411/250000)⟩, ⟨269, true, (251463/1000000)⟩, ⟨16, true, (85757/200000)⟩, ⟨256, false, (321199/1000000)⟩, ⟨67, false, (142247/500000)⟩, ⟨56, false, (243913/500000)⟩, ⟨346, true, (105383/1000000)⟩, ⟨368, true, (6479/50000)⟩, ⟨579, true, (149011/1000000)⟩, ⟨479, true, (110489/500000)⟩, ⟨236, true, (1147/10000)⟩, ⟨467, true, (21601/200000)⟩, ⟨378, true, (13147/62500)⟩, ⟨367, true, (197519/1000000)⟩, ⟨267, true, (44471/200000)⟩, ⟨247, true, (105999/250000)⟩, ⟨156, true, (125657/500000)⟩, ⟨567, true, (8447/50000)⟩, ⟨457, true, (21427/125000)⟩, ⟨569, true, (153969/1000000)⟩, ⟨469, true, (152861/1000000)⟩, ⟨146, true, (18571/100000)⟩, ⟨456, true, (93703/1000000)⟩, ⟨136, false, (125539/250000)⟩, ⟨135, false, (354369/500000)⟩, ⟨13, true, (99163/250000)⟩, ⟨248, true, (6199/40000)⟩, ⟨28, true, (80737/500000)⟩, ⟨139, true, (316993/1000000)⟩, ⟨89, true, (57091/100000)⟩, ⟨58, true, (579263/1000000)⟩, ⟨39, true, (30649/62500)⟩, ⟨35, false, (164311/200000)⟩, ⟨24, true, (23037/50000)⟩, ⟨379, true, (130993/1000000)⟩, ⟨389, true, (24269/100000)⟩, ⟨38, true, (7603/50000)⟩, ⟨256, true, (71131/500000)⟩, ⟨47, true, (56459/250000)⟩, ⟨246, false, (26161/125000)⟩, ⟨36, true, (6247/20000)⟩, ⟨45, true, (301139/1000000)⟩, ⟨234, true, (129023/1000000)⟩, ⟨134, true, (353681/500000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 39, 44, 45, 47, 49, 51, 52, 53, 55, 57, 59, 64, 70, 74, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [26, 67, 16, 73, 45, 52, 42], ⟨247, false, (551037/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [27, 68, 17, 74, 28, 75], ⟨357, false, (107249/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [28, 69, 18, 75, 48, 26], ⟨147, true, (82699/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [29, 70, 19, 76, 78, 22], ⟨157, true, (154889/1000000)⟩⟩, ⟨.polynomial 43, [18, 71], ⟨124, true, (141571/200000)⟩⟩, ⟨.polynomial 44, [19, 72], ⟨134, true, (141571/200000)⟩⟩, ⟨.polynomial 102, [49, 88, 15], ⟨34, true, (510733/1000000)⟩⟩, ⟨.polynomial 45, [48, 7, 4], ⟨14, true, (272053/500000)⟩⟩]
def state59 : List Endpoint := [⟨14, true, (272053/500000)⟩, ⟨34, true, (510733/1000000)⟩, ⟨134, true, (141571/200000)⟩, ⟨124, true, (141571/200000)⟩, ⟨157, true, (154889/1000000)⟩, ⟨147, true, (82699/500000)⟩, ⟨357, false, (107249/250000)⟩, ⟨247, false, (551037/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 77, [49, 88, 20], ⟨49, true, (269907/500000)⟩⟩, ⟨.polynomial 46, [90, 9, 5], ⟨15, true, (400761/1000000)⟩⟩, ⟨.polynomial 47, [91, 90, 21], ⟨59, true, (335011/1000000)⟩⟩, ⟨.polynomial 103, [89, 51, 36], ⟨245, true, (65793/200000)⟩⟩, ⟨.polynomial 79, [90, 16, 35], ⟨249, true, (124331/250000)⟩⟩, ⟨.polynomial 2, [22, 87, 38], ⟨345, true, (146043/500000)⟩⟩, ⟨.polynomial 49, [88, 24, 82], ⟨358, true, (15779/50000)⟩⟩, ⟨.polynomial 98, [88, 31, 82], ⟨136, true, (383519/1000000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (383519/1000000)⟩, ⟨358, true, (15779/50000)⟩, ⟨345, true, (146043/500000)⟩, ⟨249, true, (124331/250000)⟩, ⟨245, true, (65793/200000)⟩, ⟨59, true, (335011/1000000)⟩, ⟨15, true, (400761/1000000)⟩, ⟨49, true, (269907/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 50, [36, 84, 81], ⟨578, true, (17747/50000)⟩⟩, ⟨.polynomial 83, [101, 46, 53, 96, 80], ⟨234, true, (12933/100000)⟩⟩, ⟨.polynomial 8, [102, 3, 101, 97, 77], ⟨235, true, (45123/250000)⟩⟩, ⟨.polynomial 92, [103, 3, 47, 32, 67], ⟨123, true, (39349/250000)⟩⟩, ⟨.polynomial 104, [104, 58, 54, 99, 79], ⟨239, true, (73459/500000)⟩⟩, ⟨.polynomial 53, [49, 6, 60, 96, 56], ⟨138, true, (260643/1000000)⟩⟩, ⟨.polynomial 105, [66, 100, 104, 10, 86], ⟨456, true, (5863/62500)⟩⟩, ⟨.polynomial 11, [15, 101, 105, 18, 87], ⟨146, true, (186389/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (186389/1000000)⟩, ⟨456, true, (5863/62500)⟩, ⟨138, true, (260643/1000000)⟩, ⟨239, true, (73459/500000)⟩, ⟨123, true, (39349/250000)⟩, ⟨235, true, (45123/250000)⟩, ⟨234, true, (12933/100000)⟩, ⟨578, true, (17747/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 85, [106, 11, 15, 102, 88], ⟨469, true, (154407/1000000)⟩⟩, ⟨.polynomial 12, [7, 1, 103, 19, 77], ⟨346, true, (105607/1000000)⟩⟩, ⟨.polynomial 54, [109, 98, 16, 12, 53], ⟨45, true, (303789/1000000)⟩⟩, ⟨.polynomial 60, [7, 24, 22, 100, 77], ⟨127, true, (22081/200000)⟩⟩, ⟨.polynomial 61, [22, 97, 59, 100, 55], ⟨149, true, (21/125)⟩⟩, ⟨.polynomial 15, [23, 96, 102, 5, 55], ⟨147, true, (33123/200000)⟩⟩, ⟨.polynomial 94, [45, 41, 67, 13, 28], ⟨789, true, (36289/200000)⟩⟩, ⟨.polynomial 106, [15, 72, 98, 24, 104, 113, 89], ⟨367, true, (6211/31250)⟩⟩]
def state62 : List Endpoint := [⟨367, true, (6211/31250)⟩, ⟨789, true, (36289/200000)⟩, ⟨147, true, (33123/200000)⟩, ⟨149, true, (21/125)⟩, ⟨127, true, (22081/200000)⟩, ⟨45, true, (303789/1000000)⟩, ⟨346, true, (105607/1000000)⟩, ⟨469, true, (154407/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 95, [18, 37, 104, 75, 107, 114, 82], ⟨56, true, (55791/200000)⟩⟩, ⟨.polynomial 99, [21, 113, 104, 35, 20, 114, 34], ⟨259, true, (269259/1000000)⟩⟩, ⟨.polynomial 63, [62, 112, 18, 70, 39, 16, 86], ⟨36, true, (157963/500000)⟩⟩, ⟨.polynomial 64, [63, 53, 108, 71, 35, 17, 87], ⟨37, true, (135507/500000)⟩⟩, ⟨.polynomial 65, [9, 113, 107, 38, 25, 54, 92], ⟨257, true, (232031/1000000)⟩⟩, ⟨.polynomial 20, [73, 111, 115, 120, 119, 18, 88], ⟨26, true, (137403/500000)⟩⟩, ⟨.polynomial 67, [11, 111, 59, 66, 119, 32, 65], ⟨47, true, (228681/1000000)⟩⟩, ⟨.polynomial 68, [6, 112, 59, 67, 120, 23, 66], ⟨67, true, (90739/500000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (90739/500000)⟩, ⟨47, true, (228681/1000000)⟩, ⟨26, true, (137403/500000)⟩, ⟨257, true, (232031/1000000)⟩, ⟨37, true, (135507/500000)⟩, ⟨36, true, (157963/500000)⟩, ⟨259, true, (269259/1000000)⟩, ⟨56, true, (55791/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨67, true, (90739/500000)⟩, ⟨47, true, (228681/1000000)⟩, ⟨26, true, (137403/500000)⟩, ⟨257, true, (232031/1000000)⟩, ⟨37, true, (135507/500000)⟩, ⟨36, true, (157963/500000)⟩, ⟨259, true, (269259/1000000)⟩, ⟨56, true, (55791/200000)⟩, ⟨367, true, (6211/31250)⟩, ⟨789, true, (36289/200000)⟩, ⟨147, true, (33123/200000)⟩, ⟨149, true, (21/125)⟩, ⟨127, true, (22081/200000)⟩, ⟨45, true, (303789/1000000)⟩, ⟨346, true, (105607/1000000)⟩, ⟨469, true, (154407/1000000)⟩, ⟨146, true, (186389/1000000)⟩, ⟨456, true, (5863/62500)⟩, ⟨138, true, (260643/1000000)⟩, ⟨239, true, (73459/500000)⟩, ⟨123, true, (39349/250000)⟩, ⟨235, true, (45123/250000)⟩, ⟨234, true, (12933/100000)⟩, ⟨578, true, (17747/50000)⟩, ⟨358, true, (15779/50000)⟩, ⟨59, true, (335011/1000000)⟩, ⟨15, true, (400761/1000000)⟩, ⟨14, true, (272053/500000)⟩, ⟨134, true, (141571/200000)⟩, ⟨124, true, (141571/200000)⟩, ⟨157, true, (154889/1000000)⟩, ⟨357, false, (107249/250000)⟩, ⟨247, false, (551037/1000000)⟩, ⟨17, true, (19109/125000)⟩, ⟨27, true, (31873/200000)⟩, ⟨567, false, (73411/250000)⟩, ⟨269, true, (251463/1000000)⟩, ⟨256, false, (321199/1000000)⟩, ⟨67, false, (142247/500000)⟩, ⟨56, false, (243913/500000)⟩, ⟨368, true, (6479/50000)⟩, ⟨479, true, (110489/500000)⟩, ⟨236, true, (1147/10000)⟩, ⟨267, true, (44471/200000)⟩, ⟨569, true, (153969/1000000)⟩, ⟨135, false, (354369/500000)⟩, ⟨13, true, (99163/250000)⟩, ⟨28, true, (80737/500000)⟩, ⟨89, true, (57091/100000)⟩, ⟨58, true, (579263/1000000)⟩, ⟨39, true, (30649/62500)⟩, ⟨24, true, (23037/50000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 52, 53, 57, 62, 67, 68, 70, 72, 73, 74, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 69, [86, 18, 23, 46, 49, 78, 45], ⟨78, true, (308857/1000000)⟩⟩, ⟨.polynomial 22, [22, 17, 80, 30, 43, 78, 56], ⟨256, true, (142701/1000000)⟩⟩, ⟨.polynomial 88, [91, 75, 86, 9, 49, 81, 39], ⟨38, true, (154449/1000000)⟩⟩, ⟨.polynomial 100, [0, 47, 51, 82, 53, 76, 42], ⟨389, true, (125537/500000)⟩⟩, ⟨.polynomial 25, [92, 74, 90, 44, 8, 77, 35], ⟨68, true, (42733/200000)⟩⟩, ⟨.polynomial 101, [27, 76, 33, 87, 25, 46, 62], ⟨379, true, (66133/500000)⟩⟩, ⟨.polynomial 96, [57, 33, 63], ⟨12, true, (30647/200000)⟩⟩, ⟨.polynomial 28, [9, 94, 90], ⟨24, true, (230403/500000)⟩⟩]
def state64 : List Endpoint := [⟨24, true, (230403/500000)⟩, ⟨12, true, (30647/200000)⟩, ⟨379, true, (66133/500000)⟩, ⟨68, true, (42733/200000)⟩, ⟨389, true, (125537/500000)⟩, ⟨38, true, (154449/1000000)⟩, ⟨256, true, (142701/1000000)⟩, ⟨78, true, (308857/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 29, [13, 95, 22], ⟨34, true, (514533/1000000)⟩⟩, ⟨.polynomial 89, [13, 94, 3], ⟨39, true, (12407/25000)⟩⟩, ⟨.polynomial 30, [11, 43, 20], ⟨14, true, (17099/31250)⟩⟩, ⟨.polynomial 72, [98, 6, 86], ⟨48, true, (79933/200000)⟩⟩, ⟨.polynomial 73, [13, 97, 53], ⟨49, true, (542659/1000000)⟩⟩, ⟨.polynomial 107, [99, 51, 48], ⟨56, false, (242569/500000)⟩⟩, ⟨.polynomial 33, [13, 99, 23], ⟨89, true, (291651/500000)⟩⟩, ⟨.polynomial 34, [98, 13, 32], ⟨245, true, (329509/1000000)⟩⟩]
def state65 : List Endpoint := [⟨245, true, (329509/1000000)⟩, ⟨89, true, (291651/500000)⟩, ⟨56, false, (242569/500000)⟩, ⟨49, true, (542659/1000000)⟩, ⟨48, true, (79933/200000)⟩, ⟨14, true, (17099/31250)⟩, ⟨39, true, (12407/25000)⟩, ⟨34, true, (514533/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 90, [99, 52, 31], ⟨249, true, (49887/100000)⟩⟩, ⟨.polynomial 74, [29, 60, 89], ⟨126, true, (2661/6250)⟩⟩, ⟨.polynomial 35, [32, 97, 35], ⟨345, true, (58483/200000)⟩⟩, ⟨.polynomial 36, [97, 27, 91], ⟨136, true, (24047/62500)⟩⟩, ⟨.polynomial 37, [98, 14, 91], ⟨139, true, (159133/500000)⟩⟩, ⟨.polynomial 75, [13, 83], ⟨28, true, (161497/1000000)⟩⟩, ⟨.polynomial 76, [10, 91], ⟨248, true, (77809/500000)⟩⟩, ⟨.polynomial 39, [49], ⟨13, true, (400761/1000000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (400761/1000000)⟩, ⟨248, true, (77809/500000)⟩, ⟨28, true, (161497/1000000)⟩, ⟨139, true, (159133/500000)⟩, ⟨136, true, (24047/62500)⟩, ⟨345, true, (58483/200000)⟩, ⟨126, true, (2661/6250)⟩, ⟨249, true, (49887/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨13, true, (400761/1000000)⟩, ⟨248, true, (77809/500000)⟩, ⟨28, true, (161497/1000000)⟩, ⟨139, true, (159133/500000)⟩, ⟨136, true, (24047/62500)⟩, ⟨345, true, (58483/200000)⟩, ⟨126, true, (2661/6250)⟩, ⟨249, true, (49887/100000)⟩, ⟨245, true, (329509/1000000)⟩, ⟨89, true, (291651/500000)⟩, ⟨56, false, (242569/500000)⟩, ⟨49, true, (542659/1000000)⟩, ⟨14, true, (17099/31250)⟩, ⟨39, true, (12407/25000)⟩, ⟨34, true, (514533/1000000)⟩, ⟨24, true, (230403/500000)⟩, ⟨12, true, (30647/200000)⟩, ⟨68, true, (42733/200000)⟩, ⟨389, true, (125537/500000)⟩, ⟨256, true, (142701/1000000)⟩, ⟨67, true, (90739/500000)⟩, ⟨47, true, (228681/1000000)⟩, ⟨26, true, (137403/500000)⟩, ⟨257, true, (232031/1000000)⟩, ⟨36, true, (157963/500000)⟩, ⟨259, true, (269259/1000000)⟩, ⟨56, true, (55791/200000)⟩, ⟨147, true, (33123/200000)⟩, ⟨149, true, (21/125)⟩, ⟨45, true, (303789/1000000)⟩, ⟨346, true, (105607/1000000)⟩, ⟨239, true, (73459/500000)⟩, ⟨123, true, (39349/250000)⟩, ⟨235, true, (45123/250000)⟩, ⟨234, true, (12933/100000)⟩, ⟨358, true, (15779/50000)⟩, ⟨59, true, (335011/1000000)⟩, ⟨15, true, (400761/1000000)⟩, ⟨134, true, (141571/200000)⟩, ⟨124, true, (141571/200000)⟩, ⟨157, true, (154889/1000000)⟩, ⟨247, false, (551037/1000000)⟩, ⟨17, true, (19109/125000)⟩, ⟨27, true, (31873/200000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 34, 35, 37, 38, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [5], ⟨135, false, (141517/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [62, 76, 80, 23, 1, 33, 48], ⟨136, false, (62651/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 77, 81, 24, 31, 10], ⟨456, true, (23571/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [64, 78, 82, 25, 15, 42], ⟨146, true, (37369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [65, 79, 83, 26, 15, 11], ⟨469, true, (7753/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 80, 84, 27, 41, 30, 73], ⟨569, true, (155271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [65, 80, 83, 49, 35, 14, 74], ⟨457, true, (34421/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [66, 81, 84, 50, 33, 26, 1], ⟨567, true, (170607/1000000)⟩⟩]
def state67 : List Endpoint := [⟨567, true, (170607/1000000)⟩, ⟨457, true, (34421/200000)⟩, ⟨569, true, (155271/1000000)⟩, ⟨469, true, (7753/50000)⟩, ⟨146, true, (37369/200000)⟩, ⟨456, true, (23571/250000)⟩, ⟨136, false, (62651/125000)⟩, ⟨135, false, (141517/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 38, 87, 32, 45, 80, 77], ⟨156, true, (125997/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 49, 51, 87, 24, 17, 48], ⟨247, true, (106243/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 50, 52, 88, 32, 29, 16], ⟨267, true, (223143/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 51, 53, 89, 25, 16, 49], ⟨347, true, (417997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [64, 52, 54, 90, 36, 83, 16], ⟨367, true, (199019/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 53, 55, 91, 92, 10, 9], ⟨467, true, (108343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 79, 31, 40, 95, 47, 90], ⟨236, true, (11487/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [59, 79, 35, 57, 26, 43, 10], ⟨479, true, (27919/125000)⟩⟩]
def state68 : List Endpoint := [⟨479, true, (27919/125000)⟩, ⟨236, true, (11487/100000)⟩, ⟨467, true, (108343/1000000)⟩, ⟨367, true, (199019/1000000)⟩, ⟨347, true, (417997/1000000)⟩, ⟨267, true, (223143/1000000)⟩, ⟨247, true, (106243/250000)⟩, ⟨156, true, (125997/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [60, 80, 36, 58, 52, 82, 10], ⟨579, true, (37491/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 14, 36, 92, 93, 90, 52], ⟨368, true, (8099/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 14, 24, 93, 52, 56], ⟨346, true, (26419/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [60, 5, 8, 94, 69, 42], ⟨256, false, (39989/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [68, 17, 91, 1, 20, 32, 57], ⟨16, true, (433571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [69, 18, 92, 2, 52, 28, 46], ⟨269, true, (51389/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [69, 49, 92, 10, 103, 37, 38], ⟨27, true, (16437/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [21, 87, 10, 93, 37, 78, 102], ⟨47, false, (67799/200000)⟩⟩]
def state69 : List Endpoint := [⟨47, false, (67799/200000)⟩, ⟨27, true, (16437/100000)⟩, ⟨269, true, (51389/200000)⟩, ⟨16, true, (433571/1000000)⟩, ⟨256, false, (39989/125000)⟩, ⟨346, true, (26419/250000)⟩, ⟨368, true, (8099/62500)⟩, ⟨579, true, (37491/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [22, 88, 11, 94, 24, 3], ⟨17, true, (154811/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [23, 89, 12, 95, 24, 96], ⟨357, false, (213871/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [24, 90, 13, 96, 64, 22], ⟨147, true, (166013/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [25, 91, 14, 97, 99, 18], ⟨157, true, (38827/250000)⟩⟩, ⟨.polynomial 43, [14, 92], ⟨124, true, (708193/1000000)⟩⟩, ⟨.polynomial 44, [15, 93], ⟨134, true, (708193/1000000)⟩⟩, ⟨.polynomial 102, [54, 109, 11], ⟨34, true, (257301/500000)⟩⟩, ⟨.polynomial 45, [52, 6, 4], ⟨14, true, (109901/200000)⟩⟩]
def state70 : List Endpoint := [⟨14, true, (109901/200000)⟩, ⟨34, true, (257301/500000)⟩, ⟨134, true, (708193/1000000)⟩, ⟨124, true, (708193/1000000)⟩, ⟨157, true, (38827/250000)⟩, ⟨147, true, (166013/1000000)⟩, ⟨357, false, (213871/500000)⟩, ⟨17, true, (154811/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨14, true, (109901/200000)⟩, ⟨34, true, (257301/500000)⟩, ⟨134, true, (708193/1000000)⟩, ⟨124, true, (708193/1000000)⟩, ⟨157, true, (38827/250000)⟩, ⟨147, true, (166013/1000000)⟩, ⟨357, false, (213871/500000)⟩, ⟨17, true, (154811/1000000)⟩, ⟨47, false, (67799/200000)⟩, ⟨27, true, (16437/100000)⟩, ⟨269, true, (51389/200000)⟩, ⟨16, true, (433571/1000000)⟩, ⟨256, false, (39989/125000)⟩, ⟨346, true, (26419/250000)⟩, ⟨368, true, (8099/62500)⟩, ⟨579, true, (37491/250000)⟩, ⟨479, true, (27919/125000)⟩, ⟨236, true, (11487/100000)⟩, ⟨367, true, (199019/1000000)⟩, ⟨267, true, (223143/1000000)⟩, ⟨247, true, (106243/250000)⟩, ⟨567, true, (170607/1000000)⟩, ⟨457, true, (34421/200000)⟩, ⟨569, true, (155271/1000000)⟩, ⟨469, true, (7753/50000)⟩, ⟨456, true, (23571/250000)⟩, ⟨136, false, (62651/125000)⟩, ⟨135, false, (141517/200000)⟩, ⟨13, true, (400761/1000000)⟩, ⟨248, true, (77809/500000)⟩, ⟨28, true, (161497/1000000)⟩, ⟨139, true, (159133/500000)⟩, ⟨89, true, (291651/500000)⟩, ⟨56, false, (242569/500000)⟩, ⟨39, true, (12407/25000)⟩, ⟨24, true, (230403/500000)⟩, ⟨389, true, (125537/500000)⟩, ⟨256, true, (142701/1000000)⟩, ⟨47, true, (228681/1000000)⟩, ⟨36, true, (157963/500000)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨26, false, (438673/1000000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 41, 42, 45, 47, 50, 51, 53, 56, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [38, 74, 16], ⟨49, true, (545033/1000000)⟩⟩, ⟨.polynomial 46, [76, 8, 5], ⟨15, true, (403119/1000000)⟩⟩, ⟨.polynomial 47, [77, 76, 17], ⟨59, true, (83991/250000)⟩⟩, ⟨.polynomial 103, [75, 40, 28], ⟨245, true, (65997/200000)⟩⟩, ⟨.polynomial 79, [76, 14, 28], ⟨249, true, (101001/200000)⟩⟩, ⟨.polynomial 2, [18, 73, 30], ⟨345, true, (1831/6250)⟩⟩, ⟨.polynomial 49, [74, 20, 68], ⟨358, true, (4931/15625)⟩⟩, ⟨.polynomial 98, [74, 25, 68], ⟨136, true, (385019/1000000)⟩⟩]
def state71 : List Endpoint := [⟨136, true, (385019/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨345, true, (1831/6250)⟩, ⟨249, true, (101001/200000)⟩, ⟨245, true, (65997/200000)⟩, ⟨59, true, (83991/250000)⟩, ⟨15, true, (403119/1000000)⟩, ⟨49, true, (545033/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 83, [86, 37, 43, 81, 65], ⟨234, true, (129479/1000000)⟩⟩, ⟨.polynomial 92, [87, 1, 37, 26, 51], ⟨123, true, (19839/125000)⟩⟩, ⟨.polynomial 104, [88, 46, 44, 83, 63], ⟨239, true, (7489/50000)⟩⟩, ⟨.polynomial 108, [46, 77, 11, 7, 57], ⟨45, true, (303799/1000000)⟩⟩, ⟨.polynomial 105, [0, 84, 88, 8, 70], ⟨456, true, (23589/250000)⟩⟩, ⟨.polynomial 11, [13, 85, 89, 16, 71], ⟨146, true, (187243/1000000)⟩⟩, ⟨.polynomial 85, [90, 9, 13, 86, 72], ⟨469, true, (156327/1000000)⟩⟩, ⟨.polynomial 12, [6, 1, 87, 17, 61], ⟨346, true, (52903/500000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (52903/500000)⟩, ⟨469, true, (156327/1000000)⟩, ⟨146, true, (187243/1000000)⟩, ⟨456, true, (23589/250000)⟩, ⟨45, true, (303799/1000000)⟩, ⟨239, true, (7489/50000)⟩, ⟨123, true, (19839/125000)⟩, ⟨234, true, (129479/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 54, [93, 82, 14, 10, 43], ⟨45, true, (76439/250000)⟩⟩, ⟨.polynomial 60, [7, 22, 20, 84, 61], ⟨127, true, (55411/500000)⟩⟩, ⟨.polynomial 61, [20, 81, 49, 84, 45], ⟨149, true, (8431/50000)⟩⟩, ⟨.polynomial 15, [21, 80, 86, 5, 45], ⟨147, true, (166149/1000000)⟩⟩, ⟨.polynomial 106, [12, 58, 81, 21, 87, 96, 72], ⟨367, true, (201249/1000000)⟩⟩, ⟨.polynomial 95, [15, 32, 87, 60, 90, 97, 65], ⟨56, true, (281813/1000000)⟩⟩, ⟨.polynomial 99, [18, 96, 87, 31, 17, 97, 30], ⟨259, true, (68541/250000)⟩⟩, ⟨.polynomial 63, [51, 95, 15, 58, 34, 14, 69], ⟨36, true, (159009/500000)⟩⟩]
def state73 : List Endpoint := [⟨36, true, (159009/500000)⟩, ⟨259, true, (68541/250000)⟩, ⟨56, true, (281813/1000000)⟩, ⟨367, true, (201249/1000000)⟩, ⟨147, true, (166149/1000000)⟩, ⟨149, true, (8431/50000)⟩, ⟨127, true, (55411/500000)⟩, ⟨45, true, (76439/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 64, [52, 44, 91, 59, 31, 15, 70], ⟨37, true, (34231/125000)⟩⟩, ⟨.polynomial 20, [68, 70, 60, 93, 101, 65, 102], ⟨246, false, (20923/100000)⟩⟩, ⟨.polynomial 109, [61, 18, 98, 54, 102, 16, 70], ⟨26, true, (275763/1000000)⟩⟩, ⟨.polynomial 67, [10, 94, 49, 55, 102, 29, 54], ⟨47, true, (115371/500000)⟩⟩, ⟨.polynomial 68, [6, 95, 49, 56, 103, 20, 55], ⟨67, true, (184271/1000000)⟩⟩, ⟨.polynomial 22, [69, 15, 97, 32, 46, 95, 73], ⟨256, true, (142959/1000000)⟩⟩, ⟨.polynomial 88, [108, 92, 103, 8, 60, 98, 42], ⟨38, true, (155907/1000000)⟩⟩, ⟨.polynomial 100, [0, 54, 63, 99, 65, 93, 64], ⟨389, true, (64213/250000)⟩⟩]
def state74 : List Endpoint := [⟨389, true, (64213/250000)⟩, ⟨38, true, (155907/1000000)⟩, ⟨256, true, (142959/1000000)⟩, ⟨67, true, (184271/1000000)⟩, ⟨47, true, (115371/500000)⟩, ⟨26, true, (275763/1000000)⟩, ⟨246, false, (20923/100000)⟩, ⟨37, true, (34231/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨389, true, (64213/250000)⟩, ⟨256, true, (142959/1000000)⟩, ⟨67, true, (184271/1000000)⟩, ⟨47, true, (115371/500000)⟩, ⟨26, true, (275763/1000000)⟩, ⟨246, false, (20923/100000)⟩, ⟨37, true, (34231/125000)⟩, ⟨36, true, (159009/500000)⟩, ⟨259, true, (68541/250000)⟩, ⟨56, true, (281813/1000000)⟩, ⟨367, true, (201249/1000000)⟩, ⟨147, true, (166149/1000000)⟩, ⟨149, true, (8431/50000)⟩, ⟨127, true, (55411/500000)⟩, ⟨45, true, (76439/250000)⟩, ⟨346, true, (52903/500000)⟩, ⟨469, true, (156327/1000000)⟩, ⟨456, true, (23589/250000)⟩, ⟨239, true, (7489/50000)⟩, ⟨123, true, (19839/125000)⟩, ⟨234, true, (129479/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨59, true, (83991/250000)⟩, ⟨15, true, (403119/1000000)⟩, ⟨14, true, (109901/200000)⟩, ⟨134, true, (708193/1000000)⟩, ⟨124, true, (708193/1000000)⟩, ⟨157, true, (38827/250000)⟩, ⟨357, false, (213871/500000)⟩, ⟨17, true, (154811/1000000)⟩, ⟨27, true, (16437/100000)⟩, ⟨269, true, (51389/200000)⟩, ⟨368, true, (8099/62500)⟩, ⟨479, true, (27919/125000)⟩, ⟨267, true, (223143/1000000)⟩, ⟨24, true, (230403/500000)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨34, false, (1885053463/2500000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 29, 30, 32, 34, 35, 36, 38, 39, 41, 42, 46, 48, 51, 67, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 25, [72, 54, 70, 32, 6, 57, 28], ⟨68, true, (53727/250000)⟩⟩, ⟨.polynomial 101, [21, 56, 26, 67, 20, 34, 42], ⟨379, true, (133103/1000000)⟩⟩, ⟨.polynomial 96, [37, 26, 43], ⟨12, true, (1587/10000)⟩⟩, ⟨.polynomial 28, [7, 74, 70], ⟨24, true, (461763/1000000)⟩⟩, ⟨.polynomial 29, [11, 75, 19], ⟨34, true, (64603/125000)⟩⟩, ⟨.polynomial 89, [11, 74, 3], ⟨39, true, (499951/1000000)⟩⟩, ⟨.polynomial 30, [9, 35, 17], ⟨14, true, (275851/500000)⟩⟩, ⟨.polynomial 72, [78, 6, 66], ⟨48, true, (100227/250000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (100227/250000)⟩, ⟨14, true, (275851/500000)⟩, ⟨39, true, (499951/1000000)⟩, ⟨34, true, (64603/125000)⟩, ⟨24, true, (461763/1000000)⟩, ⟨12, true, (1587/10000)⟩, ⟨379, true, (133103/1000000)⟩, ⟨68, true, (53727/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 73, [11, 77, 41], ⟨49, true, (273547/500000)⟩⟩, ⟨.polynomial 34, [76, 10, 26], ⟨245, true, (66063/200000)⟩⟩, ⟨.polynomial 90, [77, 41, 26], ⟨249, true, (15821/31250)⟩⟩, ⟨.polynomial 74, [24, 45, 67], ⟨126, true, (85393/200000)⟩⟩, ⟨.polynomial 35, [27, 75, 29], ⟨345, true, (146581/500000)⟩⟩, ⟨.polynomial 36, [75, 23, 69], ⟨136, true, (387249/1000000)⟩⟩, ⟨.polynomial 37, [76, 12, 69], ⟨139, true, (319103/1000000)⟩⟩, ⟨.polynomial 76, [7, 68], ⟨248, true, (78051/500000)⟩⟩]
def state76 : List Endpoint := [⟨248, true, (78051/500000)⟩, ⟨139, true, (319103/1000000)⟩, ⟨136, true, (387249/1000000)⟩, ⟨345, true, (146581/500000)⟩, ⟨126, true, (85393/200000)⟩, ⟨249, true, (15821/31250)⟩, ⟨245, true, (66063/200000)⟩, ⟨49, true, (273547/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 39, [39], ⟨13, true, (403119/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨135, false, (353419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 85, 89, 22, 1, 37, 57], ⟨136, false, (500661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [72, 86, 90, 23, 33, 9], ⟨456, true, (11837/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [73, 87, 91, 24, 13, 46], ⟨146, true, (18757/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [74, 88, 92, 25, 12, 10], ⟨469, true, (156823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 89, 93, 26, 44, 30, 82], ⟨569, true, (156143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [74, 89, 92, 53, 37, 13, 83], ⟨457, true, (43149/250000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (43149/250000)⟩, ⟨569, true, (156143/1000000)⟩, ⟨469, true, (156823/1000000)⟩, ⟨146, true, (18757/100000)⟩, ⟨456, true, (11837/125000)⟩, ⟨136, false, (500661/1000000)⟩, ⟨135, false, (353419/500000)⟩, ⟨13, true, (403119/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 90, 93, 54, 33, 25, 1], ⟨567, true, (42909/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 40, 96, 32, 48, 89, 86], ⟨156, true, (126193/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 53, 55, 96, 22, 16, 52], ⟨247, true, (425839/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 54, 56, 97, 31, 28, 15], ⟨267, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 55, 57, 98, 23, 15, 53], ⟨347, true, (1677/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 56, 58, 99, 100, 9, 8], ⟨467, true, (108573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 87, 29, 39, 103, 66, 98], ⟨236, true, (57499/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [68, 87, 33, 60, 22, 43, 9], ⟨479, true, (112623/500000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (112623/500000)⟩, ⟨236, true, (57499/500000)⟩, ⟨467, true, (108573/1000000)⟩, ⟨347, true, (1677/4000)⟩, ⟨267, true, (111917/500000)⟩, ⟨247, true, (425839/1000000)⟩, ⟨156, true, (126193/500000)⟩, ⟨567, true, (42909/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [69, 88, 34, 61, 54, 90, 9], ⟨579, true, (150577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 12, 21, 100, 53, 58], ⟨346, true, (1654/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [74, 14, 97, 0, 17, 27, 57], ⟨16, true, (436417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [75, 15, 98, 1, 53, 24, 43], ⟨269, true, (261399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [75, 47, 98, 7, 109, 32, 33], ⟨27, true, (167321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [76, 48, 99, 8, 56, 63], ⟨127, true, (1732/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [19, 94, 48, 100, 33, 85, 109], ⟨47, false, (67631/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [20, 95, 49, 101, 22, 4], ⟨17, true, (155947/1000000)⟩⟩]
def state79 : List Endpoint := [⟨17, true, (155947/1000000)⟩, ⟨47, false, (67631/200000)⟩, ⟨127, true, (1732/15625)⟩, ⟨27, true, (167321/1000000)⟩, ⟨269, true, (261399/1000000)⟩, ⟨16, true, (436417/1000000)⟩, ⟨346, true, (1654/15625)⟩, ⟨579, true, (150577/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨17, true, (155947/1000000)⟩, ⟨47, false, (67631/200000)⟩, ⟨127, true, (1732/15625)⟩, ⟨27, true, (167321/1000000)⟩, ⟨269, true, (261399/1000000)⟩, ⟨16, true, (436417/1000000)⟩, ⟨346, true, (1654/15625)⟩, ⟨579, true, (150577/1000000)⟩, ⟨479, true, (112623/500000)⟩, ⟨236, true, (57499/500000)⟩, ⟨467, true, (108573/1000000)⟩, ⟨267, true, (111917/500000)⟩, ⟨247, true, (425839/1000000)⟩, ⟨156, true, (126193/500000)⟩, ⟨567, true, (42909/250000)⟩, ⟨457, true, (43149/250000)⟩, ⟨469, true, (156823/1000000)⟩, ⟨146, true, (18757/100000)⟩, ⟨456, true, (11837/125000)⟩, ⟨136, false, (500661/1000000)⟩, ⟨135, false, (353419/500000)⟩, ⟨13, true, (403119/1000000)⟩, ⟨248, true, (78051/500000)⟩, ⟨139, true, (319103/1000000)⟩, ⟨136, true, (387249/1000000)⟩, ⟨39, true, (499951/1000000)⟩, ⟨24, true, (461763/1000000)⟩, ⟨389, true, (64213/250000)⟩, ⟨256, true, (142959/1000000)⟩, ⟨47, true, (115371/500000)⟩, ⟨246, false, (20923/100000)⟩, ⟨36, true, (159009/500000)⟩, ⟨367, true, (201249/1000000)⟩, ⟨234, true, (129479/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨134, true, (708193/1000000)⟩, ⟨368, true, (8099/62500)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨38, false, (464038210811/1000000000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 34, 36, 40, 41, 43, 45, 47, 50, 60, 61, 65, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [19, 56, 32, 62, 33, 42, 30], ⟨247, false, (137511/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [20, 57, 33, 63, 21, 64], ⟨357, false, (426967/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 58, 34, 64, 37, 19], ⟨147, true, (166391/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 59, 35, 65, 67, 16], ⟨157, true, (3111/20000)⟩⟩, ⟨.polynomial 43, [14, 60], ⟨124, true, (708423/1000000)⟩⟩, ⟨.polynomial 44, [15, 61], ⟨134, true, (708423/1000000)⟩⟩, ⟨.polynomial 102, [37, 77, 12], ⟨34, true, (258437/500000)⟩⟩, ⟨.polynomial 45, [36, 7, 4], ⟨14, true, (13827/25000)⟩⟩]
def state80 : List Endpoint := [⟨14, true, (13827/25000)⟩, ⟨34, true, (258437/500000)⟩, ⟨134, true, (708423/1000000)⟩, ⟨124, true, (708423/1000000)⟩, ⟨157, true, (3111/20000)⟩, ⟨147, true, (166391/1000000)⟩, ⟨357, false, (426967/1000000)⟩, ⟨247, false, (137511/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 77, [37, 77, 16], ⟨49, true, (137247/250000)⟩⟩, ⟨.polynomial 46, [79, 9, 5], ⟨15, true, (404497/1000000)⟩⟩, ⟨.polynomial 47, [80, 79, 17], ⟨59, true, (336577/1000000)⟩⟩, ⟨.polynomial 103, [78, 39, 29], ⟨245, true, (66131/200000)⟩⟩, ⟨.polynomial 79, [79, 16, 28], ⟨249, true, (255611/500000)⟩⟩, ⟨.polynomial 81, [15, 24, 69], ⟨126, true, (213841/500000)⟩⟩, ⟨.polynomial 2, [20, 77, 32], ⟨345, true, (18347/62500)⟩⟩, ⟨.polynomial 83, [88, 37, 41, 83, 67], ⟨234, true, (129781/1000000)⟩⟩]
def state81 : List Endpoint := [⟨234, true, (129781/1000000)⟩, ⟨345, true, (18347/62500)⟩, ⟨126, true, (213841/500000)⟩, ⟨249, true, (255611/500000)⟩, ⟨245, true, (66131/200000)⟩, ⟨59, true, (336577/1000000)⟩, ⟨15, true, (404497/1000000)⟩, ⟨49, true, (137247/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 92, [89, 40, 37, 25, 55], ⟨123, true, (7987/50000)⟩⟩, ⟨.polynomial 104, [90, 44, 42, 85, 66], ⟨239, true, (75837/500000)⟩⟩, ⟨.polynomial 108, [44, 79, 10, 6, 60], ⟨45, true, (19113/62500)⟩⟩, ⟨.polynomial 105, [0, 86, 90, 7, 72], ⟨456, true, (18951/200000)⟩⟩, ⟨.polynomial 11, [12, 87, 91, 15, 73], ⟨146, true, (18781/100000)⟩⟩, ⟨.polynomial 85, [92, 8, 12, 88, 74], ⟨469, true, (157841/1000000)⟩⟩, ⟨.polynomial 12, [6, 1, 89, 16, 64], ⟨346, true, (1656/15625)⟩⟩, ⟨.polynomial 54, [95, 84, 13, 8, 43], ⟨45, true, (306989/1000000)⟩⟩]
def state82 : List Endpoint := [⟨45, true, (306989/1000000)⟩, ⟨346, true, (1656/15625)⟩, ⟨469, true, (157841/1000000)⟩, ⟨146, true, (18781/100000)⟩, ⟨456, true, (18951/200000)⟩, ⟨45, true, (19113/62500)⟩, ⟨239, true, (75837/500000)⟩, ⟨123, true, (7987/50000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 60, [7, 21, 19, 86, 64], ⟨127, true, (889/8000)⟩⟩, ⟨.polynomial 61, [19, 83, 48, 86, 45], ⟨149, true, (169027/1000000)⟩⟩, ⟨.polynomial 15, [20, 82, 88, 5, 45], ⟨147, true, (166479/1000000)⟩⟩, ⟨.polynomial 106, [51, 56, 83, 20, 89, 98, 75], ⟨367, true, (40673/200000)⟩⟩, ⟨.polynomial 95, [13, 33, 89, 59, 92, 99, 68], ⟨56, true, (283547/1000000)⟩⟩, ⟨.polynomial 99, [17, 98, 89, 32, 16, 99, 30], ⟨259, true, (277551/1000000)⟩⟩, ⟨.polynomial 63, [51, 97, 54, 56, 35, 14, 72], ⟨36, true, (64101/200000)⟩⟩, ⟨.polynomial 64, [52, 43, 93, 57, 31, 15, 73], ⟨37, true, (275767/1000000)⟩⟩]
def state83 : List Endpoint := [⟨37, true, (275767/1000000)⟩, ⟨36, true, (64101/200000)⟩, ⟨259, true, (277551/1000000)⟩, ⟨56, true, (283547/1000000)⟩, ⟨367, true, (40673/200000)⟩, ⟨147, true, (166479/1000000)⟩, ⟨149, true, (169027/1000000)⟩, ⟨127, true, (889/8000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 65, [8, 98, 92, 35, 21, 44, 78], ⟨257, true, (234941/1000000)⟩⟩, ⟨.polynomial 109, [59, 57, 100, 54, 104, 16, 73], ⟨26, true, (138911/500000)⟩⟩, ⟨.polynomial 67, [10, 96, 49, 55, 104, 28, 54], ⟨47, true, (232033/1000000)⟩⟩, ⟨.polynomial 68, [6, 97, 49, 56, 105, 59, 55], ⟨67, true, (5817/31250)⟩⟩, ⟨.polynomial 22, [73, 15, 99, 31, 45, 97, 76], ⟨256, true, (143133/1000000)⟩⟩, ⟨.polynomial 25, [109, 91, 107, 73, 5, 94, 35], ⟨68, true, (53929/250000)⟩⟩, ⟨.polynomial 96, [64, 30, 80], ⟨12, true, (5101/31250)⟩⟩, ⟨.polynomial 28, [5, 110, 106], ⟨24, true, (231911/500000)⟩⟩]
def state84 : List Endpoint := [⟨24, true, (231911/500000)⟩, ⟨12, true, (5101/31250)⟩, ⟨68, true, (53929/250000)⟩, ⟨256, true, (143133/1000000)⟩, ⟨67, true, (5817/31250)⟩, ⟨47, true, (232033/1000000)⟩, ⟨26, true, (138911/500000)⟩, ⟨257, true, (234941/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨24, true, (231911/500000)⟩, ⟨12, true, (5101/31250)⟩, ⟨68, true, (53929/250000)⟩, ⟨256, true, (143133/1000000)⟩, ⟨67, true, (5817/31250)⟩, ⟨47, true, (232033/1000000)⟩, ⟨26, true, (138911/500000)⟩, ⟨257, true, (234941/1000000)⟩, ⟨36, true, (64101/200000)⟩, ⟨259, true, (277551/1000000)⟩, ⟨56, true, (283547/1000000)⟩, ⟨367, true, (40673/200000)⟩, ⟨147, true, (166479/1000000)⟩, ⟨149, true, (169027/1000000)⟩, ⟨127, true, (889/8000)⟩, ⟨45, true, (306989/1000000)⟩, ⟨346, true, (1656/15625)⟩, ⟨469, true, (157841/1000000)⟩, ⟨146, true, (18781/100000)⟩, ⟨456, true, (18951/200000)⟩, ⟨239, true, (75837/500000)⟩, ⟨123, true, (7987/50000)⟩, ⟨234, true, (129781/1000000)⟩, ⟨126, true, (213841/500000)⟩, ⟨59, true, (336577/1000000)⟩, ⟨15, true, (404497/1000000)⟩, ⟨134, true, (708423/1000000)⟩, ⟨157, true, (3111/20000)⟩, ⟨247, false, (137511/250000)⟩, ⟨17, true, (155947/1000000)⟩, ⟨27, true, (167321/1000000)⟩, ⟨269, true, (261399/1000000)⟩, ⟨479, true, (112623/500000)⟩, ⟨267, true, (111917/500000)⟩, ⟨358, true, (4931/15625)⟩, ⟨368, true, (8099/62500)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨245, false, (141453580411/250000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨48, false, (83059/125000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨13, false, (618947478811/1000000000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 29, 30, 34, 36, 39, 40, 43, 44, 48, 51, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 29, [8, 69, 16], ⟨34, true, (519489/1000000)⟩⟩, ⟨.polynomial 30, [6, 30, 13], ⟨14, true, (554459/1000000)⟩⟩, ⟨.polynomial 72, [71, 4, 59], ⟨48, true, (100429/250000)⟩⟩, ⟨.polynomial 73, [8, 70, 35], ⟨49, true, (550279/1000000)⟩⟩, ⟨.polynomial 34, [69, 7, 23], ⟨245, true, (41361/125000)⟩⟩, ⟨.polynomial 110, [70, 28, 23], ⟨124, true, (177123/250000)⟩⟩, ⟨.polynomial 90, [71, 37, 23], ⟨249, true, (6403/12500)⟩⟩, ⟨.polynomial 111, [14, 21, 34], ⟨125, true, (31351/62500)⟩⟩]
def state85 : List Endpoint := [⟨125, true, (31351/62500)⟩, ⟨249, true, (6403/12500)⟩, ⟨124, true, (177123/250000)⟩, ⟨245, true, (41361/125000)⟩, ⟨49, true, (550279/1000000)⟩, ⟨48, true, (100429/250000)⟩, ⟨14, true, (554459/1000000)⟩, ⟨34, true, (519489/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 74, [22, 41, 62], ⟨126, true, (427959/1000000)⟩⟩, ⟨.polynomial 35, [25, 70, 28], ⟨345, true, (293739/1000000)⟩⟩, ⟨.polynomial 36, [70, 21, 64], ⟨136, true, (77873/200000)⟩⟩, ⟨.polynomial 75, [11, 57], ⟨28, true, (81277/500000)⟩⟩, ⟨.polynomial 76, [9, 63], ⟨248, true, (2444/15625)⟩⟩, ⟨.polynomial 39, [38], ⟨13, true, (404497/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨135, false, (706261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 80, 84, 21, 1, 36, 54], ⟨136, false, (500303/1000000)⟩⟩]
def state86 : List Endpoint := [⟨136, false, (500303/1000000)⟩, ⟨135, false, (706261/1000000)⟩, ⟨13, true, (404497/1000000)⟩, ⟨248, true, (2444/15625)⟩, ⟨28, true, (81277/500000)⟩, ⟨136, true, (77873/200000)⟩, ⟨345, true, (293739/1000000)⟩, ⟨126, true, (427959/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 81, 85, 22, 31, 11], ⟨456, true, (18993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 82, 86, 23, 15, 11], ⟨146, true, (7521/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [69, 83, 87, 24, 14, 11], ⟨469, true, (31637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [70, 84, 88, 25, 44, 11, 78], ⟨156, true, (252839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [71, 85, 89, 26, 44, 29, 78], ⟨569, true, (78369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 85, 88, 51, 36, 16, 79], ⟨457, true, (34583/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [71, 86, 89, 52, 32, 25, 1], ⟨567, true, (86147/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 50, 52, 91, 23, 18, 17], ⟨247, true, (21341/50000)⟩⟩]
def state87 : List Endpoint := [⟨247, true, (21341/50000)⟩, ⟨567, true, (86147/500000)⟩, ⟨457, true, (34583/200000)⟩, ⟨569, true, (78369/500000)⟩, ⟨156, true, (252839/1000000)⟩, ⟨469, true, (31637/200000)⟩, ⟨146, true, (7521/40000)⟩, ⟨456, true, (18993/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 51, 53, 92, 30, 27, 15], ⟨267, true, (224699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 52, 54, 93, 24, 15, 51], ⟨347, true, (420423/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 53, 55, 94, 95, 9, 8], ⟨467, true, (108721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 82, 29, 37, 98, 63, 93], ⟨236, true, (2877/25000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [65, 82, 32, 57, 24, 41, 9], ⟨479, true, (226633/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [66, 83, 33, 58, 53, 85, 8], ⟨579, true, (150971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [71, 12, 21, 95, 71], ⟨126, false, (285293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 13, 22, 96, 53, 57], ⟨346, true, (106017/1000000)⟩⟩]
def state88 : List Endpoint := [⟨346, true, (106017/1000000)⟩, ⟨126, false, (285293/500000)⟩, ⟨579, true, (150971/1000000)⟩, ⟨479, true, (226633/1000000)⟩, ⟨236, true, (2877/25000)⟩, ⟨467, true, (108721/1000000)⟩, ⟨347, true, (420423/1000000)⟩, ⟨267, true, (224699/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [60, 5, 7, 97, 74, 39], ⟨256, false, (318587/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 0,3, true⟩, [2, 87, 8, 47, 104, 81, 71], ⟨37, false, (60349/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [74, 17, 95, 2, 20, 32, 59], ⟨16, true, (54763/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [75, 18, 96, 3, 55, 28, 44], ⟨269, true, (66159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [75, 48, 96, 10, 107, 36, 37], ⟨27, true, (84967/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [76, 49, 97, 11, 58, 31], ⟨127, true, (2223/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,4, true⟩, [22, 92, 49, 98, 37, 85, 107], ⟨47, false, (84347/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [23, 93, 50, 99, 25, 4], ⟨17, true, (39157/250000)⟩⟩]
def state89 : List Endpoint := [⟨17, true, (39157/250000)⟩, ⟨47, false, (84347/250000)⟩, ⟨127, true, (2223/20000)⟩, ⟨27, true, (84967/500000)⟩, ⟨269, true, (66159/250000)⟩, ⟨16, true, (54763/125000)⟩, ⟨37, false, (60349/125000)⟩, ⟨256, false, (318587/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨17, true, (39157/250000)⟩, ⟨47, false, (84347/250000)⟩, ⟨127, true, (2223/20000)⟩, ⟨27, true, (84967/500000)⟩, ⟨269, true, (66159/250000)⟩, ⟨16, true, (54763/125000)⟩, ⟨37, false, (60349/125000)⟩, ⟨256, false, (318587/1000000)⟩, ⟨346, true, (106017/1000000)⟩, ⟨579, true, (150971/1000000)⟩, ⟨479, true, (226633/1000000)⟩, ⟨236, true, (2877/25000)⟩, ⟨467, true, (108721/1000000)⟩, ⟨267, true, (224699/1000000)⟩, ⟨247, true, (21341/50000)⟩, ⟨567, true, (86147/500000)⟩, ⟨457, true, (34583/200000)⟩, ⟨156, true, (252839/1000000)⟩, ⟨469, true, (31637/200000)⟩, ⟨146, true, (7521/40000)⟩, ⟨456, true, (18993/200000)⟩, ⟨136, false, (500303/1000000)⟩, ⟨135, false, (706261/1000000)⟩, ⟨13, true, (404497/1000000)⟩, ⟨248, true, (2444/15625)⟩, ⟨28, true, (81277/500000)⟩, ⟨136, true, (77873/200000)⟩, ⟨126, true, (427959/1000000)⟩, ⟨24, true, (231911/500000)⟩, ⟨256, true, (143133/1000000)⟩, ⟨47, true, (232033/1000000)⟩, ⟨36, true, (64101/200000)⟩, ⟨367, true, (40673/200000)⟩, ⟨134, true, (708423/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨368, true, (8099/62500)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨49, false, (199452126191/250000000000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 40, 43, 45, 48, 51, 66, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [21, 51, 32, 57, 22, 58], ⟨357, false, (106601/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [22, 52, 33, 58, 34, 20], ⟨147, true, (83319/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [23, 53, 34, 59, 61, 19], ⟨157, true, (77873/500000)⟩⟩, ⟨.polynomial 44, [15, 54], ⟨134, true, (708571/1000000)⟩⟩, ⟨.polynomial 102, [35, 70, 12], ⟨34, true, (259761/500000)⟩⟩, ⟨.polynomial 45, [35, 5, 3], ⟨14, true, (555299/1000000)⟩⟩, ⟨.polynomial 46, [71, 6, 3], ⟨15, true, (202687/500000)⟩⟩, ⟨.polynomial 47, [72, 71, 16], ⟨59, true, (336971/1000000)⟩⟩]
def state90 : List Endpoint := [⟨59, true, (336971/1000000)⟩, ⟨15, true, (202687/500000)⟩, ⟨14, true, (555299/1000000)⟩, ⟨34, true, (259761/500000)⟩, ⟨134, true, (708571/1000000)⟩, ⟨157, true, (77873/500000)⟩, ⟨147, true, (83319/500000)⟩, ⟨357, false, (106601/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 103, [70, 37, 28], ⟨245, true, (165549/500000)⟩⟩, ⟨.polynomial 112, [71, 36, 28], ⟨124, true, (88623/125000)⟩⟩, ⟨.polynomial 79, [72, 14, 28], ⟨249, true, (515821/1000000)⟩⟩, ⟨.polynomial 81, [13, 24, 62], ⟨126, true, (428849/1000000)⟩⟩, ⟨.polynomial 2, [20, 70, 32], ⟨345, true, (146991/500000)⟩⟩, ⟨.polynomial 83, [81, 37, 41, 76, 60], ⟨234, true, (3257/25000)⟩⟩, ⟨.polynomial 92, [82, 40, 37, 25, 52], ⟨123, true, (160493/1000000)⟩⟩, ⟨.polynomial 108, [43, 71, 9, 6, 56], ⟨45, true, (61473/200000)⟩⟩]
def state91 : List Endpoint := [⟨45, true, (61473/200000)⟩, ⟨123, true, (160493/1000000)⟩, ⟨234, true, (3257/25000)⟩, ⟨345, true, (146991/500000)⟩, ⟨126, true, (428849/1000000)⟩, ⟨249, true, (515821/1000000)⟩, ⟨124, true, (88623/125000)⟩, ⟨245, true, (165549/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 105, [0, 78, 82, 7, 64], ⟨456, true, (95053/1000000)⟩⟩, ⟨.polynomial 11, [11, 79, 83, 7, 65], ⟨146, true, (188223/1000000)⟩⟩, ⟨.polynomial 12, [4, 0, 80, 14, 59], ⟨346, true, (106173/1000000)⟩⟩, ⟨.polynomial 54, [86, 75, 12, 6, 41], ⟨45, true, (307851/1000000)⟩⟩, ⟨.polynomial 60, [5, 18, 10, 77, 59], ⟨127, true, (55693/500000)⟩⟩, ⟨.polynomial 15, [17, 72, 78, 3, 42], ⟨147, true, (83351/500000)⟩⟩, ⟨.polynomial 106, [48, 52, 73, 17, 79, 88, 67], ⟨367, true, (205087/1000000)⟩⟩, ⟨.polynomial 95, [10, 28, 79, 54, 82, 89, 62], ⟨56, true, (284871/1000000)⟩⟩]
def state92 : List Endpoint := [⟨56, true, (284871/1000000)⟩, ⟨367, true, (205087/1000000)⟩, ⟨147, true, (83351/500000)⟩, ⟨127, true, (55693/500000)⟩, ⟨45, true, (307851/1000000)⟩, ⟨346, true, (106173/1000000)⟩, ⟨146, true, (188223/1000000)⟩, ⟨456, true, (95053/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 99, [15, 88, 79, 27, 13, 89, 25], ⟨259, true, (70073/250000)⟩⟩, ⟨.polynomial 63, [48, 87, 51, 53, 30, 11, 66], ⟨36, true, (161629/500000)⟩⟩, ⟨.polynomial 64, [49, 40, 83, 54, 26, 12, 67], ⟨37, true, (277343/1000000)⟩⟩, ⟨.polynomial 65, [7, 88, 82, 30, 19, 41, 71], ⟨257, true, (235971/1000000)⟩⟩, ⟨.polynomial 109, [56, 54, 90, 51, 94, 13, 67], ⟨26, true, (140099/500000)⟩⟩, ⟨.polynomial 67, [9, 86, 45, 52, 94, 25, 51], ⟨47, true, (1863/8000)⟩⟩, ⟨.polynomial 68, [6, 87, 45, 53, 95, 56, 52], ⟨67, true, (9373/50000)⟩⟩, ⟨.polynomial 22, [67, 13, 89, 21, 42, 87, 70], ⟨256, true, (71651/500000)⟩⟩]
def state93 : List Endpoint := [⟨256, true, (71651/500000)⟩, ⟨67, true, (9373/50000)⟩, ⟨47, true, (1863/8000)⟩, ⟨26, true, (140099/500000)⟩, ⟨257, true, (235971/1000000)⟩, ⟨37, true, (277343/1000000)⟩, ⟨36, true, (161629/500000)⟩, ⟨259, true, (70073/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨256, true, (71651/500000)⟩, ⟨67, true, (9373/50000)⟩, ⟨47, true, (1863/8000)⟩, ⟨26, true, (140099/500000)⟩, ⟨257, true, (235971/1000000)⟩, ⟨37, true, (277343/1000000)⟩, ⟨36, true, (161629/500000)⟩, ⟨259, true, (70073/250000)⟩, ⟨56, true, (284871/1000000)⟩, ⟨367, true, (205087/1000000)⟩, ⟨147, true, (83351/500000)⟩, ⟨127, true, (55693/500000)⟩, ⟨45, true, (307851/1000000)⟩, ⟨346, true, (106173/1000000)⟩, ⟨146, true, (188223/1000000)⟩, ⟨456, true, (95053/1000000)⟩, ⟨123, true, (160493/1000000)⟩, ⟨234, true, (3257/25000)⟩, ⟨126, true, (428849/1000000)⟩, ⟨59, true, (336971/1000000)⟩, ⟨15, true, (202687/500000)⟩, ⟨14, true, (555299/1000000)⟩, ⟨134, true, (708571/1000000)⟩, ⟨157, true, (77873/500000)⟩, ⟨357, false, (106601/250000)⟩, ⟨17, true, (39157/250000)⟩, ⟨27, true, (84967/500000)⟩, ⟨37, false, (60349/125000)⟩, ⟨256, false, (318587/1000000)⟩, ⟨479, true, (226633/1000000)⟩, ⟨267, true, (224699/1000000)⟩, ⟨28, true, (81277/500000)⟩, ⟨24, true, (231911/500000)⟩, ⟨358, true, (4931/15625)⟩, ⟨368, true, (8099/62500)⟩, ⟨235, true, (45123/250000)⟩, ⟨16, false, (70277/125000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨58, false, (854747/1000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨29, false, (262931223213/500000000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 24, 25, 26, 28, 29, 31, 32, 35, 38, 39, 42, 45, 57, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 88, [66, 50, 61, 8, 31, 56, 28], ⟨38, true, (157757/1000000)⟩⟩, ⟨.polynomial 25, [66, 48, 64, 35, 6, 51, 25], ⟨68, true, (43269/200000)⟩⟩, ⟨.polynomial 101, [19, 50, 24, 61, 18, 31, 42], ⟨379, true, (134317/1000000)⟩⟩, ⟨.polynomial 96, [35, 24, 43], ⟨12, true, (16751/100000)⟩⟩, ⟨.polynomial 28, [7, 68, 64], ⟨24, true, (233099/500000)⟩⟩, ⟨.polynomial 29, [11, 69, 18], ⟨34, true, (522431/1000000)⟩⟩, ⟨.polynomial 71, [33, 69, 30], ⟨35, false, (204049/250000)⟩⟩, ⟨.polynomial 30, [9, 32, 17], ⟨14, true, (111241/200000)⟩⟩]
def state94 : List Endpoint := [⟨14, true, (111241/200000)⟩, ⟨35, false, (204049/250000)⟩, ⟨34, true, (522431/1000000)⟩, ⟨24, true, (233099/500000)⟩, ⟨12, true, (16751/100000)⟩, ⟨379, true, (134317/1000000)⟩, ⟨68, true, (43269/200000)⟩, ⟨38, true, (157757/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 72, [72, 6, 60], ⟨48, true, (80469/200000)⟩⟩, ⟨.polynomial 32, [17, 7, 59], ⟨58, true, (74277/125000)⟩⟩, ⟨.polynomial 34, [70, 10, 25], ⟨245, true, (66271/200000)⟩⟩, ⟨.polynomial 110, [71, 29, 25], ⟨124, true, (88759/125000)⟩⟩, ⟨.polynomial 111, [16, 23, 35], ⟨125, true, (503103/1000000)⟩⟩, ⟨.polynomial 74, [24, 43, 62], ⟨126, true, (85817/200000)⟩⟩, ⟨.polynomial 35, [27, 70, 29], ⟨345, true, (147113/500000)⟩⟩, ⟨.polynomial 36, [70, 24, 64], ⟨136, true, (391087/1000000)⟩⟩]
def state95 : List Endpoint := [⟨136, true, (391087/1000000)⟩, ⟨345, true, (147113/500000)⟩, ⟨126, true, (85817/200000)⟩, ⟨125, true, (503103/1000000)⟩, ⟨124, true, (88759/125000)⟩, ⟨245, true, (66271/200000)⟩, ⟨58, true, (74277/125000)⟩, ⟨48, true, (80469/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 37, [71, 13, 64], ⟨139, true, (320317/1000000)⟩⟩, ⟨.polynomial 76, [8, 63], ⟨248, true, (156661/1000000)⟩⟩, ⟨.polynomial 39, [38], ⟨13, true, (202687/500000)⟩⟩, ⟨.polynomial 41, [4], ⟨135, false, (352887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 80, 84, 23, 1, 36, 58], ⟨136, false, (25003/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 81, 85, 24, 33, 10], ⟨456, true, (95163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 82, 86, 25, 14, 10], ⟨146, true, (4713/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [69, 83, 87, 26, 43, 10, 77], ⟨156, true, (253191/1000000)⟩⟩]
def state96 : List Endpoint := [⟨156, true, (253191/1000000)⟩, ⟨146, true, (4713/25000)⟩, ⟨456, true, (95163/1000000)⟩, ⟨136, false, (25003/50000)⟩, ⟨135, false, (352887/500000)⟩, ⟨13, true, (202687/500000)⟩, ⟨248, true, (156661/1000000)⟩, ⟨139, true, (320317/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [70, 84, 88, 27, 43, 31, 77], ⟨569, true, (31441/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [69, 84, 87, 51, 37, 14, 78], ⟨457, true, (3463/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [70, 85, 88, 52, 34, 26, 1], ⟨567, true, (172831/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 50, 52, 90, 22, 16, 15], ⟨247, true, (428021/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 51, 53, 91, 31, 28, 14], ⟨267, true, (225657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 52, 54, 92, 23, 14, 51], ⟨347, true, (42159/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 53, 55, 93, 94, 8, 7], ⟨467, true, (13607/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 81, 29, 39, 97, 66, 92], ⟨236, true, (23029/200000)⟩⟩]
def state97 : List Endpoint := [⟨236, true, (23029/200000)⟩, ⟨467, true, (13607/125000)⟩, ⟨347, true, (42159/100000)⟩, ⟨267, true, (225657/1000000)⟩, ⟨247, true, (428021/1000000)⟩, ⟨567, true, (172831/1000000)⟩, ⟨457, true, (3463/20000)⟩, ⟨569, true, (31441/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [68, 81, 33, 57, 51, 83, 7], ⟨579, true, (151243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [73, 10, 19, 93, 50, 55], ⟨346, true, (106219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [73, 12, 90, 0, 15, 26, 54], ⟨16, true, (17567/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [73, 45, 90, 5, 101, 30, 31], ⟨27, true, (86233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [74, 46, 91, 6, 52, 24], ⟨127, true, (697/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 86, 46, 92, 18, 2], ⟨17, true, (157067/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 87, 47, 93, 18, 94], ⟨357, false, (212981/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 88, 48, 94, 61, 16], ⟨147, true, (83419/500000)⟩⟩]
def state98 : List Endpoint := [⟨147, true, (83419/500000)⟩, ⟨357, false, (212981/500000)⟩, ⟨17, true, (157067/1000000)⟩, ⟨127, true, (697/6250)⟩, ⟨27, true, (86233/500000)⟩, ⟨16, true, (17567/40000)⟩, ⟨346, true, (106219/1000000)⟩, ⟨579, true, (151243/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨147, true, (83419/500000)⟩, ⟨357, false, (212981/500000)⟩, ⟨17, true, (157067/1000000)⟩, ⟨127, true, (697/6250)⟩, ⟨27, true, (86233/500000)⟩, ⟨16, true, (17567/40000)⟩, ⟨346, true, (106219/1000000)⟩, ⟨579, true, (151243/1000000)⟩, ⟨236, true, (23029/200000)⟩, ⟨467, true, (13607/125000)⟩, ⟨267, true, (225657/1000000)⟩, ⟨247, true, (428021/1000000)⟩, ⟨567, true, (172831/1000000)⟩, ⟨457, true, (3463/20000)⟩, ⟨156, true, (253191/1000000)⟩, ⟨146, true, (4713/25000)⟩, ⟨456, true, (95163/1000000)⟩, ⟨136, false, (25003/50000)⟩, ⟨135, false, (352887/500000)⟩, ⟨13, true, (202687/500000)⟩, ⟨248, true, (156661/1000000)⟩, ⟨139, true, (320317/1000000)⟩, ⟨136, true, (391087/1000000)⟩, ⟨126, true, (85817/200000)⟩, ⟨58, true, (74277/125000)⟩, ⟨35, false, (204049/250000)⟩, ⟨24, true, (233099/500000)⟩, ⟨38, true, (157757/1000000)⟩, ⟨256, true, (71651/500000)⟩, ⟨47, true, (1863/8000)⟩, ⟨36, true, (161629/500000)⟩, ⟨367, true, (205087/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨368, true, (8099/62500)⟩, ⟨235, true, (45123/250000)⟩, ⟨36, false, (257831/500000)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨14, false, (718279/1000000)⟩, ⟨28, false, (88550886643/200000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨145, true, (83972924149/500000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (292507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (292507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 33, 35, 39, 40, 42, 46, 49, 73, 74, 75, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 45, 31, 50, 52, 14], ⟨157, true, (155887/1000000)⟩⟩, ⟨.polynomial 44, [10, 46], ⟨134, true, (354353/500000)⟩⟩, ⟨.polynomial 1, [6, 59, 56], ⟨29, true, (179233/500000)⟩⟩, ⟨.polynomial 102, [33, 62, 9], ⟨34, true, (522477/1000000)⟩⟩, ⟨.polynomial 45, [33, 6, 4], ⟨14, true, (27839/50000)⟩⟩, ⟨.polynomial 46, [63, 7, 4], ⟨15, true, (202977/500000)⟩⟩, ⟨.polynomial 47, [64, 63, 13], ⟨59, true, (337243/1000000)⟩⟩, ⟨.polynomial 103, [62, 35, 23], ⟨245, true, (66293/200000)⟩⟩]
def state99 : List Endpoint := [⟨245, true, (66293/200000)⟩, ⟨59, true, (337243/1000000)⟩, ⟨15, true, (202977/500000)⟩, ⟨14, true, (27839/50000)⟩, ⟨34, true, (522477/1000000)⟩, ⟨29, true, (179233/500000)⟩, ⟨134, true, (354353/500000)⟩, ⟨157, true, (155887/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 112, [63, 31, 23], ⟨124, true, (142121/200000)⟩⟩, ⟨.polynomial 81, [12, 19, 54], ⟨126, true, (430177/1000000)⟩⟩, ⟨.polynomial 50, [22, 56, 53], ⟨578, true, (358831/1000000)⟩⟩, ⟨.polynomial 83, [72, 31, 37, 67, 52], ⟨234, true, (13083/100000)⟩⟩, ⟨.polynomial 92, [73, 34, 31, 20, 47], ⟨123, true, (3221/20000)⟩⟩, ⟨.polynomial 53, [32, 45, 40, 65, 38], ⟨138, true, (67453/250000)⟩⟩, ⟨.polynomial 108, [40, 63, 9, 6, 52], ⟨45, true, (308649/1000000)⟩⟩, ⟨.polynomial 105, [0, 70, 74, 7, 57], ⟨456, true, (47649/500000)⟩⟩]
def state100 : List Endpoint := [⟨456, true, (47649/500000)⟩, ⟨45, true, (308649/1000000)⟩, ⟨138, true, (67453/250000)⟩, ⟨123, true, (3221/20000)⟩, ⟨234, true, (13083/100000)⟩, ⟨578, true, (358831/1000000)⟩, ⟨126, true, (430177/1000000)⟩, ⟨124, true, (142121/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 11, [11, 71, 75, 7, 58], ⟨146, true, (37737/200000)⟩⟩, ⟨.polynomial 12, [5, 0, 72, 15, 55], ⟨346, true, (106381/1000000)⟩⟩, ⟨.polynomial 60, [5, 18, 9, 68, 54], ⟨127, true, (55859/500000)⟩⟩, ⟨.polynomial 61, [17, 66, 40, 68, 37], ⟨149, true, (21201/125000)⟩⟩, ⟨.polynomial 15, [18, 65, 70, 3, 37], ⟨147, true, (83447/500000)⟩⟩, ⟨.polynomial 106, [43, 50, 66, 17, 71, 80, 61], ⟨367, true, (51621/250000)⟩⟩, ⟨.polynomial 63, [41, 77, 44, 48, 27, 10, 60], ⟨36, true, (32583/100000)⟩⟩, ⟨.polynomial 64, [42, 34, 73, 49, 25, 11, 61], ⟨37, true, (139391/500000)⟩⟩]
def state101 : List Endpoint := [⟨37, true, (139391/500000)⟩, ⟨36, true, (32583/100000)⟩, ⟨367, true, (51621/250000)⟩, ⟨147, true, (83447/500000)⟩, ⟨149, true, (21201/125000)⟩, ⟨127, true, (55859/500000)⟩, ⟨346, true, (106381/1000000)⟩, ⟨146, true, (37737/200000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 109, [50, 46, 79, 43, 83, 11, 60], ⟨26, true, (56487/200000)⟩⟩, ⟨.polynomial 67, [10, 75, 38, 44, 83, 23, 43], ⟨47, true, (58377/250000)⟩⟩, ⟨.polynomial 69, [84, 12, 15, 45, 50, 76, 44], ⟨78, true, (159977/500000)⟩⟩, ⟨.polynomial 22, [61, 10, 78, 18, 35, 76, 63], ⟨256, true, (143597/1000000)⟩⟩, ⟨.polynomial 25, [88, 71, 86, 61, 4, 74, 29], ⟨68, true, (216883/1000000)⟩⟩, ⟨.polynomial 96, [55, 24, 67], ⟨12, true, (171367/1000000)⟩⟩, ⟨.polynomial 28, [5, 89, 85], ⟨24, true, (93687/200000)⟩⟩, ⟨.polynomial 29, [8, 90, 13], ⟨34, true, (525211/1000000)⟩⟩]
def state102 : List Endpoint := [⟨34, true, (525211/1000000)⟩, ⟨24, true, (93687/200000)⟩, ⟨12, true, (171367/1000000)⟩, ⟨68, true, (216883/1000000)⟩, ⟨256, true, (143597/1000000)⟩, ⟨78, true, (159977/500000)⟩, ⟨47, true, (58377/250000)⟩, ⟨26, true, (56487/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨34, true, (525211/1000000)⟩, ⟨24, true, (93687/200000)⟩, ⟨12, true, (171367/1000000)⟩, ⟨68, true, (216883/1000000)⟩, ⟨256, true, (143597/1000000)⟩, ⟨78, true, (159977/500000)⟩, ⟨47, true, (58377/250000)⟩, ⟨26, true, (56487/200000)⟩, ⟨36, true, (32583/100000)⟩, ⟨367, true, (51621/250000)⟩, ⟨147, true, (83447/500000)⟩, ⟨149, true, (21201/125000)⟩, ⟨127, true, (55859/500000)⟩, ⟨346, true, (106381/1000000)⟩, ⟨146, true, (37737/200000)⟩, ⟨456, true, (47649/500000)⟩, ⟨45, true, (308649/1000000)⟩, ⟨123, true, (3221/20000)⟩, ⟨234, true, (13083/100000)⟩, ⟨126, true, (430177/1000000)⟩, ⟨59, true, (337243/1000000)⟩, ⟨15, true, (202977/500000)⟩, ⟨29, true, (179233/500000)⟩, ⟨134, true, (354353/500000)⟩, ⟨157, true, (155887/1000000)⟩, ⟨17, true, (157067/1000000)⟩, ⟨267, true, (225657/1000000)⟩, ⟨358, true, (4931/15625)⟩, ⟨134, false, (416027075851/500000000000)⟩, ⟨345, false, (207493/500000)⟩, ⟨124, false, (21290263027/25000000000)⟩, ⟨15, false, (23264338531/40000000000)⟩, ⟨24, false, (312336319/500000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 25, 26, 29, 30, 31, 34, 42, 64, 68, 69, 70, 71, 74, 76, 77, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 93] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 30, [6, 25, 10], ⟨14, true, (557469/1000000)⟩⟩, ⟨.polynomial 72, [45, 4, 37], ⟨48, true, (402883/1000000)⟩⟩, ⟨.polynomial 34, [43, 6, 17], ⟨245, true, (66379/200000)⟩⟩, ⟨.polynomial 110, [44, 22, 17], ⟨124, true, (355931/500000)⟩⟩, ⟨.polynomial 74, [16, 30, 38], ⟨126, true, (3443/8000)⟩⟩, ⟨.polynomial 113, [17, 45, 38], ⟨129, true, (148859/500000)⟩⟩, ⟨.polynomial 35, [19, 44, 21], ⟨345, true, (294679/1000000)⟩⟩, ⟨.polynomial 39, [28], ⟨13, true, (202977/500000)⟩⟩]
def state103 : List Endpoint := [⟨13, true, (202977/500000)⟩, ⟨345, true, (294679/1000000)⟩, ⟨129, true, (148859/500000)⟩, ⟨126, true, (3443/8000)⟩, ⟨124, true, (355931/500000)⟩, ⟨245, true, (66379/200000)⟩, ⟨48, true, (402883/1000000)⟩, ⟨14, true, (557469/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 41, [1], ⟨135, false, (705321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [41, 50, 53, 16, 1, 26, 37], ⟨136, false, (499891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [42, 51, 54, 17, 26, 7], ⟨456, true, (47681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [43, 52, 55, 18, 10, 7], ⟨146, true, (7559/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 36, 37, 55, 12, 5, 35], ⟨347, true, (422671/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 37, 38, 56, 57, 2, 1], ⟨467, true, (13623/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [44, 2, 9, 55, 32, 37], ⟨346, true, (4257/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 4, 53, 0, 7, 14, 36], ⟨16, true, (439909/1000000)⟩⟩]
def state104 : List Endpoint := [⟨16, true, (439909/1000000)⟩, ⟨346, true, (4257/40000)⟩, ⟨467, true, (13623/125000)⟩, ⟨347, true, (422671/1000000)⟩, ⟨146, true, (7559/40000)⟩, ⟨456, true, (47681/500000)⟩, ⟨136, false, (499891/1000000)⟩, ⟨135, false, (705321/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 26, 53, 3, 61, 17, 18], ⟨27, true, (43693/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 51, 26, 54, 9, 1], ⟨17, true, (39341/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [8, 52, 27, 55, 9, 56], ⟨357, false, (425583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 53, 28, 56, 42, 7], ⟨147, true, (33401/200000)⟩⟩]
def state105 : List Endpoint := [⟨147, true, (33401/200000)⟩, ⟨357, false, (425583/1000000)⟩, ⟨17, true, (39341/250000)⟩, ⟨27, true, (43693/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-179233/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-202977/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-402883/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-557469/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-337243/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-148859/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-4931/15625),[])]
def factor10 : Polynomial := [((705321/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-354353/500000),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((705321/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-21201/125000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-39341/250000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-13623/125000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-7559/40000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-33401/200000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-216883/1000000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-159977/500000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-32583/100000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (26409321/25000000)
end CoordinateRelation33
def factor33 : Polynomial := [((-7884873/12500000),[2]), ((7884873/12500000),[1]), ((26409321/25000000),[2, 9]), ((-26409321/25000000),[1, 9])]
def factor34 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-93687/200000),[])]
def factor35 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-202977/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (179233/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((179233/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (202977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((202977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (402883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((402883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (557469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((557469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (337243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((337243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (148859/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((148859/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨358, true, (4931/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((4931/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (294679/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((294679/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (354353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((354353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (705321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((705321/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (21201/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((21201/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (39341/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((39341/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (13623/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((13623/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (7559/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((7559/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (33401/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((33401/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (216883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((216883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (159977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((159977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (32583/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((32583/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (209/500) (3049/10000) (26409321/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨57, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (209/500) (43693/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (43693/250000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨357, false, (425583/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((425583/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨24, true, (93687/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((93687/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (202977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((202977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((1897/8000),(275747/1000000)), ((363629/1000000),(14023/31250)), ((340513/500000),(4289/6250)), ((333953/500000),(150519/200000)), ((340513/500000),(139041/200000)), ((397297/500000),(13019/15625)), ((339007/500000),(855423/1000000)), ((97781/250000),(628783/1000000)), ((22839/100000),(348073/1000000)), ((74641/125000),(165419/250000)), ((99661/100000),1), ((47819/200000),(21857/62500)), ((258679/1000000),(310527/1000000)), ((924861/1000000),1)]

def box0 : Box := [((72639/500000),(306063/1000000)), ((303053/1000000),(108117/200000)), ((292507/500000),(861709/1000000)), ((292507/500000),(32389/40000)), ((292507/500000),(32389/40000)), ((702747/1000000),(215883/250000)), ((336509/500000),(430909/500000)), ((359119/1000000),(667977/1000000)), ((163409/1000000),(406711/1000000)), ((214329/500000),(11123/15625)), ((768071/1000000),1), ((145253/1000000),(203421/500000)), ((32369/250000),(415161/1000000)), ((777201/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(72639/500000)⟩, ⟨1,1,true,(303053/1000000)⟩, ⟨2,0,false,(392429/1000000)⟩, ⟨2,5,true,(616381/1000000)⟩, ⟨3,11,false,(203421/500000)⟩, ⟨4,0,false,(306063/1000000)⟩, ⟨4,5,true,(702747/1000000)⟩, ⟨5,12,false,(415161/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((72639/500000),(306063/1000000)), ((303053/1000000),(108117/200000)), ((292507/500000),(150519/200000)), ((299439/500000),(32389/40000)), ((292507/500000),(790663/1000000)), ((702747/1000000),(215883/250000)), ((336509/500000),(430909/500000)), ((359119/1000000),(667977/1000000)), ((163409/1000000),(406711/1000000)), ((214329/500000),(11123/15625)), ((450299/500000),1), ((16647/100000),(203421/500000)), ((48747/250000),(415161/1000000)), ((777201/1000000),1)]
def cutGroup1 : List Cut := [⟨6,11,true,(16647/100000)⟩, ⟨7,12,true,(48747/250000)⟩, ⟨8,2,false,(855423/1000000)⟩, ⟨8,10,true,(24537/31250)⟩, ⟨9,2,false,(150519/200000)⟩, ⟨9,10,true,(450299/500000)⟩, ⟨10,4,false,(790663/1000000)⟩, ⟨11,3,true,(299439/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((72639/500000),(306063/1000000)), ((303053/1000000),(108117/200000)), ((292507/500000),(150519/200000)), ((299439/500000),(32389/40000)), ((292507/500000),(75621/100000)), ((702747/1000000),(834291/1000000)), ((336509/500000),(855423/1000000)), ((359119/1000000),(162537/250000)), ((22839/100000),(406711/1000000)), ((214329/500000),(676409/1000000)), ((450299/500000),1), ((16647/100000),(203421/500000)), ((48747/250000),(415161/1000000)), ((7219/8000),1)]
def cutGroup2 : List Cut := [⟨12,4,false,(75621/100000)⟩, ⟨13,13,true,(51827/62500)⟩, ⟨14,5,false,(834291/1000000)⟩, ⟨14,13,true,(7219/8000)⟩, ⟨15,6,false,(855423/1000000)⟩, ⟨16,8,true,(22839/100000)⟩, ⟨17,7,false,(162537/250000)⟩, ⟨18,9,false,(676409/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((72639/500000),(306063/1000000)), ((303053/1000000),(108117/200000)), ((292507/500000),(150519/200000)), ((299439/500000),(32389/40000)), ((292507/500000),(75621/100000)), ((702747/1000000),(834291/1000000)), ((339007/500000),(855423/1000000)), ((97781/250000),(628783/1000000)), ((22839/100000),(348073/1000000)), ((263201/500000),(165419/250000)), ((450299/500000),1), ((16647/100000),(203421/500000)), ((48747/250000),(415161/1000000)), ((7219/8000),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(628783/1000000)⟩, ⟨20,9,false,(165419/250000)⟩, ⟨21,7,true,(376423/1000000)⟩, ⟨22,9,true,(58759/125000)⟩, ⟨23,8,false,(348073/1000000)⟩, ⟨23,9,true,(263201/500000)⟩, ⟨24,6,true,(339007/500000)⟩, ⟨25,7,true,(97781/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((206877/1000000),(306063/1000000)), ((303053/1000000),(14023/31250)), ((9483/15625),(150519/200000)), ((299439/500000),(150519/200000)), ((299439/500000),(150519/200000)), ((702747/1000000),(13019/15625)), ((339007/500000),(855423/1000000)), ((97781/250000),(628783/1000000)), ((22839/100000),(348073/1000000)), ((263201/500000),(165419/250000)), ((450299/500000),1), ((206877/1000000),(203421/500000)), ((48747/250000),(415161/1000000)), ((7219/8000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(150519/200000)⟩, ⟨27,0,true,(206877/1000000)⟩, ⟨27,1,false,(14023/31250)⟩, ⟨27,2,true,(9483/15625)⟩, ⟨28,11,true,(206877/1000000)⟩, ⟨29,5,false,(13019/15625)⟩, ⟨30,3,false,(150519/200000)⟩, ⟨30,4,true,(299439/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1897/8000),(293811/1000000)), ((363629/1000000),(14023/31250)), ((340513/500000),(150519/200000)), ((333953/500000),(150519/200000)), ((7589/12500),(150519/200000)), ((702747/1000000),(13019/15625)), ((339007/500000),(855423/1000000)), ((97781/250000),(628783/1000000)), ((22839/100000),(348073/1000000)), ((74641/125000),(165419/250000)), ((450299/500000),1), ((206877/1000000),(203421/500000)), ((48747/250000),(415161/1000000)), ((7219/8000),1)]
def cutGroup5 : List Cut := [⟨31,4,true,(7589/12500)⟩, ⟨32,2,true,(7589/12500)⟩, ⟨33,9,true,(74641/125000)⟩, ⟨34,0,true,(1897/8000)⟩, ⟨34,1,true,(363629/1000000)⟩, ⟨34,3,true,(333953/500000)⟩, ⟨2,0,false,(293811/1000000)⟩, ⟨2,2,true,(340513/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1897/8000),(275747/1000000)), ((363629/1000000),(14023/31250)), ((340513/500000),(150519/200000)), ((333953/500000),(150519/200000)), ((340513/500000),(150519/200000)), ((397297/500000),(13019/15625)), ((339007/500000),(855423/1000000)), ((97781/250000),(628783/1000000)), ((22839/100000),(348073/1000000)), ((74641/125000),(165419/250000)), ((450299/500000),1), ((47819/200000),(21857/62500)), ((48747/250000),(310527/1000000)), ((7219/8000),1)]
def cutGroup6 : List Cut := [⟨2,5,true,(77653/100000)⟩, ⟨3,11,false,(21857/62500)⟩, ⟨4,0,false,(275747/1000000)⟩, ⟨4,5,true,(397297/500000)⟩, ⟨5,4,true,(9954/15625)⟩, ⟨5,12,false,(310527/1000000)⟩, ⟨35,4,true,(340513/500000)⟩, ⟨6,11,true,(47819/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨7,12,true,(258679/1000000)⟩, ⟨7,13,true,(908191/1000000)⟩, ⟨8,10,true,(452967/500000)⟩, ⟨9,2,false,(4289/6250)⟩, ⟨9,4,false,(139041/200000)⟩, ⟨9,10,true,(99661/100000)⟩, ⟨13,13,true,(924861/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor14.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor14 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hFPR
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  exact coordinate_false p hbox hs hstate105


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmpmppmmm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmppmmmp
