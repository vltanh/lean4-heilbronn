module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmppmpl

/-! The scalar contradiction of the HA/RE route Rmpppmmppmplh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmplh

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

open MixedSigns.RE_HA (base)

def splitBox : Box := [((12441/100000),(227591/500000)), ((152913/500000),(485403/1000000)), ((640489/1000000),(873751/1000000)), ((516421/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(861047/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90617/250000)), ((204489/1000000),(133097/250000)), ((831771/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17204624057/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-238774165979/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-79610562441/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-92374852587/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-37601345633/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-48413229649/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4858306039/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((25707419889/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17920355113/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2112619407/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11413451983/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1300863659/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43435636263/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((81710096233/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((10399972479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((82771502417/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673147287369/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨138, false, (541712634869/1000000000000)⟩, ⟨137, false, (864401326947/2000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨129, false, (105171858659/200000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨127, false, (278818102249/500000000000)⟩, ⟨258, false, (13359477521/20000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨239, false, (22717/40000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨78, false, (723651/2000000)⟩, ⟨17, false, (575130074387/1000000000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (736637/1000000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨25, false, (82771502417/125000000000)⟩, ⟨24, false, (130438017719/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (13980526421/125000000000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (150494705707/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133415155201/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨249, true, (19115663587/50000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (375488733379/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (11390299803/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (160925419203/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((160925419203/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (812983247149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((812983247149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (662000458833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((662000458833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (541712634869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((541712634869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (864401326947/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((864401326947/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (334631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((334631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (873751/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((873751/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (183731873/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((183731873/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (861047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((861047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (182726354929/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((182726354929/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (313696330077/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((313696330077/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (105171858659/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((105171858659/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (354284289373/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((354284289373/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (278818102249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((278818102249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (13359477521/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((13359477521/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (204947220089/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((204947220089/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (781429919839/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((781429919839/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (861047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((861047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (22717/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((22717/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (19560404699/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((19560404699/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (22717/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((22717/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87559/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87559/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (723651/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((723651/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (575130074387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((575130074387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87559/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87559/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (736637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((736637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (736637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((736637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (673147287369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673147287369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (83128202917/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((83128202917/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (826557248721/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((826557248721/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (643637315387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((643637315387/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873751/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873751/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (161961389923/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((161961389923/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (50678972627/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((50678972627/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (82771502417/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((82771502417/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (130438017719/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((130438017719/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (516205498799/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-516205498799/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (13980526421/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-13980526421/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (138953/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-138953/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (150494705707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-150494705707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133415155201/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133415155201/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (33096047257/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-33096047257/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126249/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126249/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87291994771/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87291994771/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (19115663587/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-19115663587/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (375488733379/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-375488733379/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (11390299803/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-11390299803/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (6640522479/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-6640522479/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,6,9⟩
def clause : Clause := [[(1,[123, 169]), (-1,[126, 139]), (-1,[129, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 2 3 1 9
def clause : Clause := [[(-1,[123, 789]), (1,[139, 278]), (-1,[129, 378]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 2 3 8 9
def clause : Clause := [[(-1,[238, 179]), (-1,[389, 127]), (1,[289, 137]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 1 0 2 4 7
def clause : Clause := [[(-1,[24, 137]), (-1,[247, 13]), (-1,[47, 123]), (1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C110

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C90.terms (by
      have h := p.upper_area.2
      norm_num [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    signed_clause hs C110.terms (by
      have h := p.upper_area.1
      norm_num [C110.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 87, 69], ⟨24, true, (149951/500000)⟩⟩, ⟨.polynomial 1, [89, 86, 48], ⟨45, true, (74461/250000)⟩⟩, ⟨.polynomial 2, [100, 85, 99, 91, 33], ⟨28, true, (109207/1000000)⟩⟩, ⟨.polynomial 3, [95, 88, 94, 91, 30], ⟨36, true, (147757/1000000)⟩⟩, ⟨.polynomial 4, [95, 82, 94, 86, 32], ⟨15, true, (54427/500000)⟩⟩, ⟨.polynomial 5, [93, 88, 91, 90, 32], ⟨68, true, (67213/500000)⟩⟩, ⟨.polynomial 6, [104, 61, 97, 77, 26], ⟨38, true, (64437/500000)⟩⟩, ⟨.polynomial 7, [98, 65, 0, 68, 39], ⟨358, true, (99791/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (99791/1000000)⟩, ⟨38, true, (64437/500000)⟩, ⟨68, true, (67213/500000)⟩, ⟨15, true, (54427/500000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨28, true, (109207/1000000)⟩, ⟨45, true, (74461/250000)⟩, ⟨24, true, (149951/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 66, 79, 68, 11], ⟨234, true, (138807/1000000)⟩⟩, ⟨.polynomial 9, [81, 58, 80, 61, 12], ⟨239, true, (16953/100000)⟩⟩, ⟨.polynomial 9, [82, 59, 81, 62, 28], ⟨138, true, (80853/500000)⟩⟩, ⟨.polynomial 10, [102, 51, 6, 65, 17], ⟨59, true, (54313/500000)⟩⟩, ⟨.polynomial 11, [96, 4, 95, 68, 43], ⟨578, true, (26433/250000)⟩⟩, ⟨.polynomial 12, [96, 58, 1, 59, 40], ⟨589, true, (13861/125000)⟩⟩, ⟨.polynomial 13, [104, 54, 92, 71, 16], ⟨15, true, (22833/200000)⟩⟩, ⟨.polynomial 14, [85, 68, 80, 75, 34], ⟨146, true, (58173/250000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (58173/250000)⟩, ⟨15, true, (22833/200000)⟩, ⟨589, true, (13861/125000)⟩, ⟨578, true, (26433/250000)⟩, ⟨59, true, (54313/500000)⟩, ⟨138, true, (80853/500000)⟩, ⟨239, true, (16953/100000)⟩, ⟨234, true, (138807/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 56, 80, 73, 31], ⟨139, true, (26659/125000)⟩⟩, ⟨.polynomial 16, [82, 0, 81, 70, 36], ⟨169, true, (4681/50000)⟩⟩, ⟨.polynomial 17, [88, 58, 82, 66, 33], ⟨149, true, (6301/50000)⟩⟩, ⟨.polynomial 18, [103, 69, 94, 75, 48], ⟨579, true, (62783/500000)⟩⟩, ⟨.polynomial 19, [100, 56, 95, 58, 42], ⟨179, true, (71711/500000)⟩⟩, ⟨.polynomial 20, [98, 57, 96, 58, 43], ⟨679, true, (19123/200000)⟩⟩, ⟨.polynomial 21, [19, 71, 96, 93, 31], ⟨38, true, (12999/100000)⟩⟩, ⟨.polynomial 22, [0, 69, 106, 81, 48], ⟨358, true, (26007/250000)⟩⟩]
def state2 : List Endpoint := [⟨358, true, (26007/250000)⟩, ⟨38, true, (12999/100000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (62783/500000)⟩, ⟨149, true, (6301/50000)⟩, ⟨169, true, (4681/50000)⟩, ⟨139, true, (26659/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [103, 60, 98, 62, 24], ⟨78, true, (5623/40000)⟩⟩, ⟨.polynomial 24, [103, 11, 99, 65, 25], ⟨59, true, (116287/1000000)⟩⟩, ⟨.polynomial 25, [98, 114, 79, 25, 91, 118, 52], ⟨236, true, (120491/1000000)⟩⟩, ⟨.polynomial 26, [65, 118, 78, 12, 16, 111, 51], ⟨137, true, (34341/250000)⟩⟩, ⟨.polynomial 27, [69, 99, 66, 101, 15, 100, 29], ⟨237, true, (48863/500000)⟩⟩, ⟨.polynomial 28, [6, 93, 78, 125, 103, 101, 41], ⟨39, true, (180533/500000)⟩⟩, ⟨.polynomial 29, [87, 92, 70, 3, 84, 95, 32], ⟨256, true, (32773/250000)⟩⟩, ⟨.polynomial 30, [29, 84, 116, 91, 119, 88, 61], ⟨456, true, (98329/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (98329/500000)⟩, ⟨256, true, (32773/250000)⟩, ⟨39, true, (180533/500000)⟩, ⟨237, true, (48863/500000)⟩, ⟨137, true, (34341/250000)⟩, ⟨236, true, (120491/1000000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨78, true, (5623/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [117, 4, 109, 89, 116, 85, 62], ⟨567, true, (13727/100000)⟩⟩, ⟨.polynomial 32, [100, 83, 73, 4, 97, 89, 37], ⟨259, true, (174979/1000000)⟩⟩, ⟨.polynomial 33, [11, 16, 83, 115, 108, 87, 62], ⟨168, true, (61747/500000)⟩⟩, ⟨.polynomial 34, [12, 14, 84, 115, 5, 73, 56], ⟨137, true, (148543/1000000)⟩⟩, ⟨.polynomial 35, [127, 74, 92, 115, 120, 25, 37], ⟨37, true, (166799/1000000)⟩⟩, ⟨.polynomial 36, [28, 75, 107, 88, 109, 79, 45], ⟨278, true, (30021/250000)⟩⟩, ⟨.polynomial 37, [110, 74, 102, 89, 28, 76, 48], ⟨139, true, (215687/1000000)⟩⟩, ⟨.polynomial 38, [37, 75, 85, 114, 125, 19, 63], ⟨479, true, (101279/1000000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (101279/1000000)⟩, ⟨139, true, (215687/1000000)⟩, ⟨278, true, (30021/250000)⟩, ⟨37, true, (166799/1000000)⟩, ⟨137, true, (148543/1000000)⟩, ⟨168, true, (61747/500000)⟩, ⟨259, true, (174979/1000000)⟩, ⟨567, true, (13727/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨479, true, (101279/1000000)⟩, ⟨139, true, (215687/1000000)⟩, ⟨278, true, (30021/250000)⟩, ⟨37, true, (166799/1000000)⟩, ⟨137, true, (148543/1000000)⟩, ⟨168, true, (61747/500000)⟩, ⟨259, true, (174979/1000000)⟩, ⟨567, true, (13727/100000)⟩, ⟨456, true, (98329/500000)⟩, ⟨256, true, (32773/250000)⟩, ⟨237, true, (48863/500000)⟩, ⟨236, true, (120491/1000000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨78, true, (5623/40000)⟩, ⟨358, true, (26007/250000)⟩, ⟨38, true, (12999/100000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (62783/500000)⟩, ⟨149, true, (6301/50000)⟩, ⟨169, true, (4681/50000)⟩, ⟨146, true, (58173/250000)⟩, ⟨138, true, (80853/500000)⟩, ⟨234, true, (138807/1000000)⟩, ⟨68, true, (67213/500000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨129, false, (105171858659/200000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨127, false, (278818102249/500000000000)⟩, ⟨258, false, (13359477521/20000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨239, false, (22717/40000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨17, false, (575130074387/1000000000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨25, false, (82771502417/125000000000)⟩, ⟨24, false, (130438017719/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133415155201/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨249, true, (19115663587/50000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (11390299803/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 31, 34, 36, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 93, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 114, 116, 117, 118, 121, 123, 125, 127, 128, 131, 133, 134, 135, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [94, 92, 8], ⟨45, true, (191329/500000)⟩⟩, ⟨.polynomial 40, [95, 91, 22], ⟨14, true, (104673/250000)⟩⟩, ⟨.polynomial 41, [95, 15, 64], ⟨48, true, (13063/40000)⟩⟩, ⟨.polynomial 42, [95, 91, 10], ⟨57, true, (32327/100000)⟩⟩, ⟨.polynomial 43, [94, 28, 9], ⟨18, true, (8773/25000)⟩⟩, ⟨.polynomial 44, [93, 92, 21], ⟨79, true, (56323/200000)⟩⟩, ⟨.polynomial 45, [16, 86, 77], ⟨235, true, (141863/500000)⟩⟩, ⟨.polynomial 46, [18, 86, 77], ⟨123, true, (306491/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (306491/1000000)⟩, ⟨235, true, (141863/500000)⟩, ⟨79, true, (56323/200000)⟩, ⟨18, true, (8773/25000)⟩, ⟨57, true, (32327/100000)⟩, ⟨48, true, (13063/40000)⟩, ⟨14, true, (104673/250000)⟩, ⟨45, true, (191329/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [48, 87, 29], ⟨246, false, (107071/200000)⟩⟩, ⟨.polynomial 48, [88, 86, 29], ⟨129, true, (13981/50000)⟩⟩, ⟨.polynomial 49, [84, 79, 10], ⟨349, true, (287279/1000000)⟩⟩, ⟨.polynomial 50, [82, 80, 29], ⟨359, true, (155783/500000)⟩⟩, ⟨.polynomial 51, [70, 29, 69], ⟨189, true, (164711/500000)⟩⟩, ⟨.polynomial 52, [7, 67], ⟨279, true, (17763/125000)⟩⟩, ⟨.polynomial 53, [12, 62], ⟨15, true, (143187/1000000)⟩⟩, ⟨.polynomial 54, [78, 6], ⟨248, true, (66497/500000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (66497/500000)⟩, ⟨15, true, (143187/1000000)⟩, ⟨279, true, (17763/125000)⟩, ⟨189, true, (164711/500000)⟩, ⟨359, true, (155783/500000)⟩, ⟨349, true, (287279/1000000)⟩, ⟨129, true, (13981/50000)⟩, ⟨246, false, (107071/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [8, 52], ⟨237, true, (139423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [73, 100, 110, 114, 32, 102, 90], ⟨378, true, (49137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 27, 110, 116, 107, 8, 78], ⟨169, true, (11921/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 96, 106, 117, 114, 12, 7], ⟨356, true, (364123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 97, 107, 118, 23, 3, 89], ⟨367, true, (115061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 98, 108, 119, 17, 101, 39], ⟨567, true, (8827/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [74, 93, 18, 25, 113, 36], ⟨578, true, (22471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 93, 113, 48, 36, 5, 81], ⟨678, true, (25159/250000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (25159/250000)⟩, ⟨578, true, (22471/200000)⟩, ⟨567, true, (8827/62500)⟩, ⟨367, true, (115061/1000000)⟩, ⟨356, true, (364123/1000000)⟩, ⟨169, true, (11921/100000)⟩, ⟨378, true, (49137/500000)⟩, ⟨237, true, (139423/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 94, 114, 49, 110, 92, 11], ⟨689, true, (350539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 33, 117, 119, 22, 116], ⟨68, true, (140999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [74, 34, 118, 120, 78, 102], ⟨356, false, (3843/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [75, 35, 119, 121, 73, 93], ⟨568, false, (155201/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 5, 41, 24, 117, 88, 15], ⟨179, true, (180287/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [74, 88, 117, 119, 129, 21, 12], ⟨236, true, (33757/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [74, 5, 117, 4, 29, 96, 95], ⟨456, true, (208963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [75, 88, 25, 44, 30, 97, 96], ⟨457, true, (24753/200000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (24753/200000)⟩, ⟨456, true, (208963/1000000)⟩, ⟨236, true, (33757/250000)⟩, ⟨179, true, (180287/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨68, true, (140999/1000000)⟩, ⟨689, true, (350539/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [74, 102, 111, 2, 55, 72], ⟨246, false, (507141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 103, 112, 3, 115, 22, 52], ⟨469, true, (20543/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [76, 104, 113, 4, 40, 22, 94], ⟨569, true, (150157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [2, 99, 113, 118, 119, 56], ⟨147, true, (169937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [3, 100, 114, 119, 118, 2], ⟨479, true, (5389/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 0, 23, 120, 122, 110, 105], ⟨378, true, (1799/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [75, 15, 40, 118, 115, 3, 13], ⟨679, true, (139131/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [73, 20, 116, 118, 124, 61, 107], ⟨368, true, (27609/200000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (27609/200000)⟩, ⟨679, true, (139131/1000000)⟩, ⟨378, true, (1799/15625)⟩, ⟨479, true, (5389/50000)⟩, ⟨147, true, (169937/1000000)⟩, ⟨569, true, (150157/1000000)⟩, ⟨469, true, (20543/100000)⟩, ⟨246, false, (507141/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (27609/200000)⟩, ⟨679, true, (139131/1000000)⟩, ⟨378, true, (1799/15625)⟩, ⟨479, true, (5389/50000)⟩, ⟨147, true, (169937/1000000)⟩, ⟨246, false, (507141/1000000)⟩, ⟨457, true, (24753/200000)⟩, ⟨456, true, (208963/1000000)⟩, ⟨236, true, (33757/250000)⟩, ⟨179, true, (180287/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨678, true, (25159/250000)⟩, ⟨578, true, (22471/200000)⟩, ⟨567, true, (8827/62500)⟩, ⟨367, true, (115061/1000000)⟩, ⟨356, true, (364123/1000000)⟩, ⟨169, true, (11921/100000)⟩, ⟨248, true, (66497/500000)⟩, ⟨15, true, (143187/1000000)⟩, ⟨359, true, (155783/500000)⟩, ⟨129, true, (13981/50000)⟩, ⟨123, true, (306491/1000000)⟩, ⟨235, true, (141863/500000)⟩, ⟨18, true, (8773/25000)⟩, ⟨139, true, (215687/1000000)⟩, ⟨137, true, (148543/1000000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨358, true, (26007/250000)⟩, ⟨38, true, (12999/100000)⟩, ⟨146, true, (58173/250000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨129, false, (105171858659/200000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨127, false, (278818102249/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨239, false, (22717/40000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨25, false, (82771502417/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133415155201/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 28, 30, 32, 33, 35, 41, 44, 52, 54, 55, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 138, 139, 140] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 4, 26, 74, 20, 66, 62], ⟨579, true, (17017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 4, 70, 75, 23, 83, 22], ⟨127, true, (335997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 5, 71, 76, 72, 32, 19], ⟨167, true, (113993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [14, 17, 18, 74, 76, 70, 67], ⟨478, true, (30283/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [38, 3, 73, 75, 100, 99, 97], ⟨27, true, (152061/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [38, 66, 18, 68, 28, 27, 88], ⟨237, true, (72161/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 67, 19, 69, 22, 76, 6], ⟨367, true, (27663/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [17, 19, 20, 21, 99, 38, 36], ⟨37, true, (112317/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (112317/500000)⟩, ⟨367, true, (27663/200000)⟩, ⟨237, true, (72161/500000)⟩, ⟨27, true, (152061/1000000)⟩, ⟨478, true, (30283/250000)⟩, ⟨167, true, (113993/1000000)⟩, ⟨127, true, (335997/1000000)⟩, ⟨579, true, (17017/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [40, 68, 17, 69, 32, 92], ⟨78, true, (75483/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [41, 69, 18, 70, 96, 58], ⟨79, false, (609149/1000000)⟩⟩, ⟨.polynomial 56, [94, 68], ⟨289, true, (421459/1000000)⟩⟩, ⟨.polynomial 57, [97, 4], ⟨35, true, (147633/200000)⟩⟩, ⟨.polynomial 58, [98, 24], ⟨58, true, (350243/500000)⟩⟩, ⟨.polynomial 59, [99, 25], ⟨89, true, (350243/500000)⟩⟩, ⟨.polynomial 60, [79, 11], ⟨124, true, (713843/1000000)⟩⟩, ⟨.polynomial 0, [10, 105, 96], ⟨24, true, (338061/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (338061/1000000)⟩, ⟨124, true, (713843/1000000)⟩, ⟨89, true, (350243/500000)⟩, ⟨58, true, (350243/500000)⟩, ⟨35, true, (147633/200000)⟩, ⟨289, true, (421459/1000000)⟩, ⟨79, false, (609149/1000000)⟩, ⟨78, true, (75483/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [8, 106, 90], ⟨34, true, (205317/500000)⟩⟩, ⟨.polynomial 62, [73, 9, 88], ⟨57, false, (556117/1000000)⟩⟩, ⟨.polynomial 1, [109, 107, 25], ⟨45, true, (394963/1000000)⟩⟩, ⟨.polynomial 63, [109, 10, 15], ⟨48, true, (182549/500000)⟩⟩, ⟨.polynomial 64, [109, 106, 34], ⟨57, true, (5113/15625)⟩⟩, ⟨.polynomial 65, [107, 106, 22], ⟨79, true, (325131/1000000)⟩⟩, ⟨.polynomial 66, [16, 101, 93], ⟨235, true, (165161/500000)⟩⟩, ⟨.polynomial 67, [31, 101, 93], ⟨123, true, (80257/250000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (80257/250000)⟩, ⟨235, true, (165161/500000)⟩, ⟨79, true, (325131/1000000)⟩, ⟨57, true, (5113/15625)⟩, ⟨48, true, (182549/500000)⟩, ⟨45, true, (394963/1000000)⟩, ⟨57, false, (556117/1000000)⟩, ⟨34, true, (205317/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [105, 103, 30], ⟨245, true, (61953/200000)⟩⟩, ⟨.polynomial 69, [103, 102, 42], ⟨129, true, (30521/100000)⟩⟩, ⟨.polynomial 70, [97, 95, 25], ⟨359, true, (40267/125000)⟩⟩, ⟨.polynomial 71, [29, 96, 87], ⟨389, true, (18821/62500)⟩⟩, ⟨.polynomial 72, [93, 24, 40], ⟨468, true, (19673/62500)⟩⟩, ⟨.polynomial 73, [90, 38, 89], ⟨189, true, (366287/1000000)⟩⟩, ⟨.polynomial 2, [126, 17, 125, 59, 86], ⟨28, true, (61977/500000)⟩⟩, ⟨.polynomial 74, [19, 117, 23, 120, 13], ⟨36, true, (161009/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (161009/1000000)⟩, ⟨28, true, (61977/500000)⟩, ⟨189, true, (366287/1000000)⟩, ⟨468, true, (19673/62500)⟩, ⟨389, true, (18821/62500)⟩, ⟨359, true, (40267/125000)⟩, ⟨129, true, (30521/100000)⟩, ⟨245, true, (61953/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨36, true, (161009/1000000)⟩, ⟨28, true, (61977/500000)⟩, ⟨189, true, (366287/1000000)⟩, ⟨468, true, (19673/62500)⟩, ⟨389, true, (18821/62500)⟩, ⟨359, true, (40267/125000)⟩, ⟨129, true, (30521/100000)⟩, ⟨245, true, (61953/200000)⟩, ⟨123, true, (80257/250000)⟩, ⟨235, true, (165161/500000)⟩, ⟨79, true, (325131/1000000)⟩, ⟨57, true, (5113/15625)⟩, ⟨48, true, (182549/500000)⟩, ⟨45, true, (394963/1000000)⟩, ⟨57, false, (556117/1000000)⟩, ⟨34, true, (205317/500000)⟩, ⟨24, true, (338061/1000000)⟩, ⟨124, true, (713843/1000000)⟩, ⟨89, true, (350243/500000)⟩, ⟨58, true, (350243/500000)⟩, ⟨35, true, (147633/200000)⟩, ⟨289, true, (421459/1000000)⟩, ⟨79, false, (609149/1000000)⟩, ⟨78, true, (75483/500000)⟩, ⟨37, true, (112317/500000)⟩, ⟨367, true, (27663/200000)⟩, ⟨478, true, (30283/250000)⟩, ⟨127, true, (335997/1000000)⟩, ⟨679, true, (139131/1000000)⟩, ⟨378, true, (1799/15625)⟩, ⟨246, false, (507141/1000000)⟩, ⟨179, true, (180287/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨678, true, (25159/250000)⟩, ⟨248, true, (66497/500000)⟩, ⟨15, true, (143187/1000000)⟩, ⟨139, true, (215687/1000000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨358, true, (26007/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨129, false, (105171858659/200000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨127, false, (278818102249/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨239, false, (22717/40000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨25, false, (82771502417/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133415155201/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 33, 34, 37, 41, 42, 43, 44, 50, 51, 57, 59, 60, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 118, 119, 120, 121, 122, 123, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 5, [92, 19, 12, 90, 58], ⟨68, true, (147217/1000000)⟩⟩, ⟨.polynomial 75, [91, 19, 39, 0, 57], ⟨69, true, (93953/1000000)⟩⟩, ⟨.polynomial 76, [10, 37, 88, 19, 49], ⟨234, true, (153947/1000000)⟩⟩, ⟨.polynomial 77, [11, 24, 89, 9, 50], ⟨239, true, (231007/1000000)⟩⟩, ⟨.polynomial 6, [99, 43, 24, 90, 58], ⟨38, true, (17239/125000)⟩⟩, ⟨.polynomial 7, [25, 83, 0, 85, 68], ⟨358, true, (3321/31250)⟩⟩, ⟨.polynomial 9, [14, 10, 92, 43, 58], ⟨138, true, (205541/1000000)⟩⟩, ⟨.polynomial 10, [27, 75, 43, 12, 48], ⟨59, true, (65679/500000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (65679/500000)⟩, ⟨138, true, (205541/1000000)⟩, ⟨358, true, (3321/31250)⟩, ⟨38, true, (17239/125000)⟩, ⟨239, true, (231007/1000000)⟩, ⟨234, true, (153947/1000000)⟩, ⟨69, true, (93953/1000000)⟩, ⟨68, true, (147217/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [25, 83, 90, 87, 61], ⟨146, true, (118233/500000)⟩⟩, ⟨.polynomial 78, [20, 38, 32, 85, 69], ⟨578, true, (25027/200000)⟩⟩, ⟨.polynomial 18, [21, 84, 20, 86, 70], ⟨579, true, (146801/1000000)⟩⟩, ⟨.polynomial 21, [12, 15, 29, 97, 55], ⟨38, true, (140199/1000000)⟩⟩, ⟨.polynomial 25, [20, 104, 87, 28, 94, 27, 69], ⟨236, true, (135051/1000000)⟩⟩, ⟨.polynomial 26, [80, 33, 42, 49, 6, 24, 69], ⟨137, true, (5439/31250)⟩⟩, ⟨.polynomial 79, [34, 95, 19, 107, 6, 1, 73], ⟨256, true, (69981/500000)⟩⟩, ⟨.polynomial 80, [102, 9, 49, 35, 14, 91, 48], ⟨78, true, (159153/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (159153/1000000)⟩, ⟨256, true, (69981/500000)⟩, ⟨137, true, (5439/31250)⟩, ⟨236, true, (135051/1000000)⟩, ⟨38, true, (140199/1000000)⟩, ⟨579, true, (146801/1000000)⟩, ⟨578, true, (25027/200000)⟩, ⟨146, true, (118233/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 30, [29, 91, 106, 95, 108, 93, 77], ⟨456, true, (210691/1000000)⟩⟩, ⟨.polynomial 31, [107, 3, 104, 94, 28, 92, 78], ⟨567, true, (149539/1000000)⟩⟩, ⟨.polynomial 81, [31, 47, 90, 42, 30, 94, 74], ⟨347, true, (114573/1000000)⟩⟩, ⟨.polynomial 82, [105, 50, 23, 46, 15, 86, 63], ⟨137, true, (47691/250000)⟩⟩, ⟨.polynomial 36, [17, 87, 37, 49, 28, 46, 63], ⟨278, true, (78621/500000)⟩⟩, ⟨.polynomial 37, [29, 87, 27, 50, 17, 88, 66], ⟨139, true, (1723/6250)⟩⟩, ⟨.polynomial 83, [117, 11, 31, 32, 116, 96, 84], ⟨279, true, (173881/1000000)⟩⟩, ⟨.polynomial 38, [36, 89, 95, 33, 35, 12, 79], ⟨479, true, (4303/31250)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (4303/31250)⟩, ⟨279, true, (173881/1000000)⟩, ⟨139, true, (1723/6250)⟩, ⟨278, true, (78621/500000)⟩, ⟨137, true, (47691/250000)⟩, ⟨347, true, (114573/1000000)⟩, ⟨567, true, (149539/1000000)⟩, ⟨456, true, (210691/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 84, [117, 22, 105], ⟨29, true, (279953/1000000)⟩⟩, ⟨.polynomial 85, [49, 116, 6], ⟨34, true, (432207/1000000)⟩⟩, ⟨.polynomial 86, [26, 115, 101], ⟨13, true, (347009/1000000)⟩⟩, ⟨.polynomial 39, [119, 117, 10], ⟨45, true, (396691/1000000)⟩⟩, ⟨.polynomial 40, [120, 117, 19], ⟨14, true, (211233/500000)⟩⟩, ⟨.polynomial 41, [120, 13, 55], ⟨48, true, (74657/200000)⟩⟩, ⟨.polynomial 42, [120, 117, 12], ⟨57, true, (335539/1000000)⟩⟩, ⟨.polynomial 44, [118, 29, 59], ⟨79, true, (81521/250000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (81521/250000)⟩, ⟨57, true, (335539/1000000)⟩, ⟨48, true, (74657/200000)⟩, ⟨14, true, (211233/500000)⟩, ⟨45, true, (396691/1000000)⟩, ⟨13, true, (347009/1000000)⟩, ⟨34, true, (432207/1000000)⟩, ⟨29, true, (279953/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [19, 114, 107], ⟨123, true, (321051/1000000)⟩⟩, ⟨.polynomial 87, [109, 13, 102], ⟨135, true, (270933/500000)⟩⟩, ⟨.polynomial 50, [110, 108, 23], ⟨359, true, (332801/1000000)⟩⟩, ⟨.polynomial 88, [17, 25, 69], ⟨568, true, (37531/100000)⟩⟩, ⟨.polynomial 53, [7, 94], ⟨15, true, (144477/1000000)⟩⟩, ⟨.polynomial 89, [44, 91], ⟨345, true, (34449/250000)⟩⟩, ⟨.polynomial 54, [41, 68], ⟨248, true, (6349/40000)⟩⟩, ⟨.polynomial 55, [6, 87], ⟨237, true, (73023/500000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (73023/500000)⟩, ⟨248, true, (6349/40000)⟩, ⟨345, true, (34449/250000)⟩, ⟨15, true, (144477/1000000)⟩, ⟨568, true, (37531/100000)⟩, ⟨359, true, (332801/1000000)⟩, ⟨135, true, (270933/500000)⟩, ⟨123, true, (321051/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨237, true, (73023/500000)⟩, ⟨248, true, (6349/40000)⟩, ⟨345, true, (34449/250000)⟩, ⟨15, true, (144477/1000000)⟩, ⟨568, true, (37531/100000)⟩, ⟨359, true, (332801/1000000)⟩, ⟨135, true, (270933/500000)⟩, ⟨123, true, (321051/1000000)⟩, ⟨79, true, (81521/250000)⟩, ⟨57, true, (335539/1000000)⟩, ⟨48, true, (74657/200000)⟩, ⟨45, true, (396691/1000000)⟩, ⟨13, true, (347009/1000000)⟩, ⟨34, true, (432207/1000000)⟩, ⟨29, true, (279953/1000000)⟩, ⟨479, true, (4303/31250)⟩, ⟨279, true, (173881/1000000)⟩, ⟨139, true, (1723/6250)⟩, ⟨278, true, (78621/500000)⟩, ⟨137, true, (47691/250000)⟩, ⟨347, true, (114573/1000000)⟩, ⟨567, true, (149539/1000000)⟩, ⟨456, true, (210691/1000000)⟩, ⟨78, true, (159153/1000000)⟩, ⟨256, true, (69981/500000)⟩, ⟨38, true, (140199/1000000)⟩, ⟨578, true, (25027/200000)⟩, ⟨146, true, (118233/500000)⟩, ⟨59, true, (65679/500000)⟩, ⟨138, true, (205541/1000000)⟩, ⟨234, true, (153947/1000000)⟩, ⟨69, true, (93953/1000000)⟩, ⟨36, true, (161009/1000000)⟩, ⟨189, true, (366287/1000000)⟩, ⟨468, true, (19673/62500)⟩, ⟨389, true, (18821/62500)⟩, ⟨129, true, (30521/100000)⟩, ⟨235, true, (165161/500000)⟩, ⟨57, false, (556117/1000000)⟩, ⟨24, true, (338061/1000000)⟩, ⟨124, true, (713843/1000000)⟩, ⟨89, true, (350243/500000)⟩, ⟨58, true, (350243/500000)⟩, ⟨35, true, (147633/200000)⟩, ⟨79, false, (609149/1000000)⟩, ⟨37, true, (112317/500000)⟩, ⟨367, true, (27663/200000)⟩, ⟨378, true, (1799/15625)⟩, ⟨179, true, (180287/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨129, false, (105171858659/200000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨25, false, (82771502417/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 37, 38, 40, 42, 43, 44, 46, 49, 54, 56, 57, 58, 59, 60, 62, 64, 65, 69, 71, 72, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 90, [2], ⟨135, false, (215551/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 25, 96, 99, 94, 37, 76], ⟨169, true, (30701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 88, 33, 100, 45, 39, 7], ⟨356, true, (405619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [72, 86, 12, 48, 15, 2], ⟨137, false, (201197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 86, 98, 36, 12, 85, 52], ⟨679, true, (148513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 87, 99, 37, 46, 40, 38], ⟨689, true, (11723/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [71, 28, 101, 103, 19, 49], ⟨36, true, (32339/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [72, 29, 102, 104, 17, 49], ⟨68, true, (37087/250000)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (37087/250000)⟩, ⟨36, true, (32339/200000)⟩, ⟨689, true, (11723/31250)⟩, ⟨679, true, (148513/1000000)⟩, ⟨137, false, (201197/500000)⟩, ⟨356, true, (405619/1000000)⟩, ⟨169, true, (30701/250000)⟩, ⟨135, false, (215551/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [73, 30, 103, 105, 77, 10], ⟨356, false, (153321/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [47, 30, 101, 104, 109, 46, 9], ⟨236, true, (70779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [73, 14, 2, 105, 38, 51], ⟨69, true, (6041/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 37, 34, 20, 104, 86, 44], ⟨179, true, (197727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [74, 6, 1, 4, 23, 91, 90], ⟨456, true, (27889/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [75, 86, 21, 36, 24, 92, 91], ⟨457, true, (15657/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [74, 96, 101, 4, 44, 73], ⟨246, false, (252131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 97, 102, 5, 33, 62, 89], ⟨678, true, (109427/1000000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (109427/1000000)⟩, ⟨246, false, (252131/500000)⟩, ⟨457, true, (15657/125000)⟩, ⟨456, true, (27889/125000)⟩, ⟨179, true, (197727/1000000)⟩, ⟨69, true, (6041/62500)⟩, ⟨236, true, (70779/500000)⟩, ⟨356, false, (153321/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 31, 32, 106, 107, 100, 51], ⟨378, true, (11777/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [72, 15, 103, 104, 108, 46, 52], ⟨368, true, (9357/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [69, 33, 99, 38, 118, 57, 32], ⟨27, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 34, 100, 39, 26, 59, 55], ⟨127, true, (359887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 35, 101, 40, 102, 47, 18], ⟨167, true, (579/5000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 42, 67, 104, 105, 100, 55], ⟨478, true, (126629/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [72, 96, 48, 98, 59, 29, 113], ⟨237, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 97, 49, 99, 20, 105, 5], ⟨367, true, (73383/500000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (73383/500000)⟩, ⟨237, true, (155249/1000000)⟩, ⟨478, true, (126629/1000000)⟩, ⟨167, true, (579/5000)⟩, ⟨127, true, (359887/1000000)⟩, ⟨27, true, (38289/250000)⟩, ⟨368, true, (9357/62500)⟩, ⟨378, true, (11777/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨367, true, (73383/500000)⟩, ⟨237, true, (155249/1000000)⟩, ⟨478, true, (126629/1000000)⟩, ⟨167, true, (579/5000)⟩, ⟨127, true, (359887/1000000)⟩, ⟨27, true, (38289/250000)⟩, ⟨378, true, (11777/100000)⟩, ⟨678, true, (109427/1000000)⟩, ⟨246, false, (252131/500000)⟩, ⟨457, true, (15657/125000)⟩, ⟨456, true, (27889/125000)⟩, ⟨179, true, (197727/1000000)⟩, ⟨69, true, (6041/62500)⟩, ⟨236, true, (70779/500000)⟩, ⟨356, false, (153321/250000)⟩, ⟨36, true, (32339/200000)⟩, ⟨679, true, (148513/1000000)⟩, ⟨137, false, (201197/500000)⟩, ⟨169, true, (30701/250000)⟩, ⟨135, false, (215551/250000)⟩, ⟨248, true, (6349/40000)⟩, ⟨345, true, (34449/250000)⟩, ⟨15, true, (144477/1000000)⟩, ⟨359, true, (332801/1000000)⟩, ⟨135, true, (270933/500000)⟩, ⟨57, true, (335539/1000000)⟩, ⟨139, true, (1723/6250)⟩, ⟨137, true, (47691/250000)⟩, ⟨347, true, (114573/1000000)⟩, ⟨567, true, (149539/1000000)⟩, ⟨78, true, (159153/1000000)⟩, ⟨38, true, (140199/1000000)⟩, ⟨578, true, (25027/200000)⟩, ⟨59, true, (65679/500000)⟩, ⟨89, true, (350243/500000)⟩, ⟨35, true, (147633/200000)⟩, ⟨79, false, (609149/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 29, 30, 33, 41, 43, 44, 45, 47, 49, 50, 52, 65, 67, 68, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 7, 32, 29, 35, 15, 31], ⟨37, true, (249933/1000000)⟩⟩, ⟨.polynomial 56, [35, 59], ⟨289, true, (212699/500000)⟩⟩, ⟨.polynomial 57, [80, 2], ⟨35, true, (93327/125000)⟩⟩, ⟨.polynomial 58, [81, 10], ⟨58, true, (709277/1000000)⟩⟩, ⟨.polynomial 59, [82, 11], ⟨89, true, (709277/1000000)⟩⟩, ⟨.polynomial 60, [68, 8], ⟨124, true, (14313/20000)⟩⟩, ⟨.polynomial 0, [11, 88, 82], ⟨24, true, (84789/250000)⟩⟩, ⟨.polynomial 61, [6, 89, 35], ⟨34, true, (228753/500000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (228753/500000)⟩, ⟨24, true, (84789/250000)⟩, ⟨124, true, (14313/20000)⟩, ⟨89, true, (709277/1000000)⟩, ⟨58, true, (709277/1000000)⟩, ⟨35, true, (93327/125000)⟩, ⟨289, true, (212699/500000)⟩, ⟨37, true, (249933/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [64, 7, 77], ⟨57, false, (265409/500000)⟩⟩, ⟨.polynomial 1, [92, 90, 19], ⟨45, true, (51139/125000)⟩⟩, ⟨.polynomial 63, [92, 40, 12], ⟨48, true, (189391/500000)⟩⟩, ⟨.polynomial 91, [91, 89, 14], ⟨17, true, (1509/5000)⟩⟩, ⟨.polynomial 65, [90, 24, 28], ⟨79, true, (338169/1000000)⟩⟩, ⟨.polynomial 66, [14, 87, 82], ⟨235, true, (341249/1000000)⟩⟩, ⟨.polynomial 67, [27, 87, 82], ⟨123, true, (163779/500000)⟩⟩, ⟨.polynomial 68, [91, 89, 24], ⟨245, true, (38907/125000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (38907/125000)⟩, ⟨123, true, (163779/500000)⟩, ⟨235, true, (341249/1000000)⟩, ⟨79, true, (338169/1000000)⟩, ⟨17, true, (1509/5000)⟩, ⟨48, true, (189391/500000)⟩, ⟨45, true, (51139/125000)⟩, ⟨57, false, (265409/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [89, 88, 34], ⟨129, true, (77201/250000)⟩⟩, ⟨.polynomial 71, [23, 84, 76], ⟨389, true, (30377/100000)⟩⟩, ⟨.polynomial 72, [81, 20, 25], ⟨468, true, (10283/31250)⟩⟩, ⟨.polynomial 73, [79, 30, 78], ⟨189, true, (383727/1000000)⟩⟩, ⟨.polynomial 2, [106, 16, 105, 51, 76], ⟨28, true, (128769/1000000)⟩⟩, ⟨.polynomial 74, [18, 99, 20, 102, 12], ⟨36, true, (43649/250000)⟩⟩, ⟨.polynomial 92, [103, 52, 18, 100, 13], ⟨68, true, (3043/20000)⟩⟩, ⟨.polynomial 75, [104, 18, 56, 0, 73], ⟨69, true, (98161/1000000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (98161/1000000)⟩, ⟨68, true, (3043/20000)⟩, ⟨36, true, (43649/250000)⟩, ⟨28, true, (128769/1000000)⟩, ⟨189, true, (383727/1000000)⟩, ⟨468, true, (10283/31250)⟩, ⟨389, true, (30377/100000)⟩, ⟨129, true, (77201/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [9, 44, 101, 18, 67], ⟨234, true, (33461/200000)⟩⟩, ⟨.polynomial 77, [10, 23, 102, 8, 68], ⟨239, true, (3706/15625)⟩⟩, ⟨.polynomial 7, [23, 96, 57, 47, 83], ⟨358, true, (109599/1000000)⟩⟩, ⟨.polynomial 10, [24, 88, 49, 50, 46], ⟨59, true, (68149/500000)⟩⟩, ⟨.polynomial 14, [22, 96, 101, 99, 75], ⟨146, true, (236809/1000000)⟩⟩, ⟨.polynomial 78, [54, 35, 59, 98, 83], ⟨578, true, (131431/1000000)⟩⟩, ⟨.polynomial 18, [55, 97, 17, 99, 84], ⟨579, true, (37901/250000)⟩⟩, ⟨.polynomial 21, [10, 13, 26, 108, 72], ⟨38, true, (28753/200000)⟩⟩]
def state25 : List Endpoint := [⟨38, true, (28753/200000)⟩, ⟨579, true, (37901/250000)⟩, ⟨578, true, (131431/1000000)⟩, ⟨146, true, (236809/1000000)⟩, ⟨59, true, (68149/500000)⟩, ⟨358, true, (109599/1000000)⟩, ⟨239, true, (3706/15625)⟩, ⟨234, true, (33461/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [17, 115, 100, 25, 105, 24, 83], ⟨236, true, (35483/250000)⟩⟩, ⟨.polynomial 93, [94, 34, 59, 107, 56, 37, 52], ⟨279, true, (185393/1000000)⟩⟩, ⟨.polynomial 80, [112, 7, 41, 31, 11, 103, 48], ⟨78, true, (172909/1000000)⟩⟩, ⟨.polynomial 31, [116, 62, 113, 59, 60, 103, 90], ⟨567, true, (154341/1000000)⟩⟩, ⟨.polynomial 81, [26, 42, 101, 35, 25, 105, 86], ⟨347, true, (24361/200000)⟩⟩, ⟨.polynomial 32, [112, 104, 98, 38, 20, 106, 54], ⟨259, true, (208123/1000000)⟩⟩, ⟨.polynomial 82, [115, 49, 20, 42, 12, 98, 79], ⟨137, true, (204909/1000000)⟩⟩, ⟨.polynomial 36, [14, 99, 33, 45, 24, 41, 79], ⟨278, true, (1313/8000)⟩⟩]
def state26 : List Endpoint := [⟨278, true, (1313/8000)⟩, ⟨137, true, (204909/1000000)⟩, ⟨259, true, (208123/1000000)⟩, ⟨347, true, (24361/200000)⟩, ⟨567, true, (154341/1000000)⟩, ⟨78, true, (172909/1000000)⟩, ⟨279, true, (185393/1000000)⟩, ⟨236, true, (35483/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨278, true, (1313/8000)⟩, ⟨137, true, (204909/1000000)⟩, ⟨259, true, (208123/1000000)⟩, ⟨347, true, (24361/200000)⟩, ⟨567, true, (154341/1000000)⟩, ⟨78, true, (172909/1000000)⟩, ⟨279, true, (185393/1000000)⟩, ⟨236, true, (35483/250000)⟩, ⟨38, true, (28753/200000)⟩, ⟨579, true, (37901/250000)⟩, ⟨578, true, (131431/1000000)⟩, ⟨146, true, (236809/1000000)⟩, ⟨59, true, (68149/500000)⟩, ⟨239, true, (3706/15625)⟩, ⟨234, true, (33461/200000)⟩, ⟨69, true, (98161/1000000)⟩, ⟨36, true, (43649/250000)⟩, ⟨189, true, (383727/1000000)⟩, ⟨468, true, (10283/31250)⟩, ⟨389, true, (30377/100000)⟩, ⟨129, true, (77201/250000)⟩, ⟨245, true, (38907/125000)⟩, ⟨123, true, (163779/500000)⟩, ⟨235, true, (341249/1000000)⟩, ⟨79, true, (338169/1000000)⟩, ⟨17, true, (1509/5000)⟩, ⟨48, true, (189391/500000)⟩, ⟨45, true, (51139/125000)⟩, ⟨57, false, (265409/500000)⟩, ⟨24, true, (84789/250000)⟩, ⟨124, true, (14313/20000)⟩, ⟨89, true, (709277/1000000)⟩, ⟨58, true, (709277/1000000)⟩, ⟨35, true, (93327/125000)⟩, ⟨37, true, (249933/1000000)⟩, ⟨367, true, (73383/500000)⟩, ⟨237, true, (155249/1000000)⟩, ⟨378, true, (11777/100000)⟩, ⟨678, true, (109427/1000000)⟩, ⟨246, false, (252131/500000)⟩, ⟨179, true, (197727/1000000)⟩, ⟨679, true, (148513/1000000)⟩, ⟨79, false, (609149/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 46, 47, 48, 51, 56, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [22, 64, 20, 37, 13, 65, 48], ⟨139, true, (283359/1000000)⟩⟩, ⟨.polynomial 38, [28, 65, 71, 25, 27, 10, 57], ⟨479, true, (28991/200000)⟩⟩, ⟨.polynomial 84, [91, 17, 79], ⟨29, true, (284161/1000000)⟩⟩, ⟨.polynomial 94, [64, 19, 89], ⟨356, false, (121231/200000)⟩⟩, ⟨.polynomial 86, [20, 89, 77], ⟨13, true, (90149/250000)⟩⟩, ⟨.polynomial 42, [91, 88, 9], ⟨57, true, (340341/1000000)⟩⟩, ⟨.polynomial 44, [89, 21, 47], ⟨79, true, (169837/500000)⟩⟩, ⟨.polynomial 46, [14, 85, 80], ⟨123, true, (81983/250000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (81983/250000)⟩, ⟨79, true, (169837/500000)⟩, ⟨57, true, (340341/1000000)⟩, ⟨13, true, (90149/250000)⟩, ⟨356, false, (121231/200000)⟩, ⟨29, true, (284161/1000000)⟩, ⟨479, true, (28991/200000)⟩, ⟨139, true, (283359/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 95, [8, 14, 72], ⟨289, true, (221259/500000)⟩⟩, ⟨.polynomial 87, [83, 10, 76], ⟨135, true, (556011/1000000)⟩⟩, ⟨.polynomial 50, [84, 82, 19], ⟨359, true, (84401/250000)⟩⟩, ⟨.polynomial 88, [15, 21, 49], ⟨568, true, (395199/1000000)⟩⟩, ⟨.polynomial 96, [37, 40], ⟨15, true, (363/2500)⟩⟩, ⟨.polynomial 89, [34, 67], ⟨345, true, (6923/50000)⟩⟩, ⟨.polynomial 54, [32, 53], ⟨248, true, (20857/125000)⟩⟩, ⟨.polynomial 90, [1], ⟨135, false, (43077/50000)⟩⟩]
def state28 : List Endpoint := [⟨135, false, (43077/50000)⟩, ⟨248, true, (20857/125000)⟩, ⟨345, true, (6923/50000)⟩, ⟨15, true, (363/2500)⟩, ⟨568, true, (395199/1000000)⟩, ⟨359, true, (84401/250000)⟩, ⟨135, true, (556011/1000000)⟩, ⟨289, true, (221259/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 93, 31, 105, 49, 39, 5], ⟨356, true, (413367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [78, 91, 11, 51, 12, 1], ⟨137, false, (3167/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 91, 103, 34, 11, 90, 58], ⟨679, true, (3141/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [79, 92, 104, 35, 50, 38, 36], ⟨689, true, (384051/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [48, 24, 103, 106, 52, 25], ⟨68, true, (483/3125)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [49, 25, 104, 107, 112, 44, 57], ⟨236, true, (147399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [78, 10, 1, 108, 34, 53], ⟨69, true, (49697/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [79, 11, 2, 109, 107, 89, 40], ⟨169, true, (123879/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (123879/1000000)⟩, ⟨69, true, (49697/500000)⟩, ⟨236, true, (147399/1000000)⟩, ⟨68, true, (483/3125)⟩, ⟨689, true, (384051/1000000)⟩, ⟨679, true, (3141/20000)⟩, ⟨137, false, (3167/8000)⟩, ⟨356, true, (413367/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 34, 29, 18, 108, 90, 41], ⟨179, true, (41201/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [67, 6, 2, 108, 33, 62, 44], ⟨368, true, (38217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [81, 6, 3, 5, 53, 96, 95], ⟨456, true, (57913/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [82, 91, 20, 32, 54, 97, 96], ⟨457, true, (5063/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [81, 101, 106, 6, 42, 80], ⟨246, false, (501721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 102, 107, 7, 31, 18, 95], ⟨569, true, (40353/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 103, 108, 8, 30, 67, 95], ⟨678, true, (111237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 29, 37, 112, 113, 106, 50], ⟨378, true, (29521/250000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (29521/250000)⟩, ⟨678, true, (111237/1000000)⟩, ⟨569, true, (40353/250000)⟩, ⟨246, false, (501721/1000000)⟩, ⟨457, true, (5063/40000)⟩, ⟨456, true, (57913/250000)⟩, ⟨368, true, (38217/250000)⟩, ⟨179, true, (41201/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨378, true, (29521/250000)⟩, ⟨678, true, (111237/1000000)⟩, ⟨569, true, (40353/250000)⟩, ⟨246, false, (501721/1000000)⟩, ⟨457, true, (5063/40000)⟩, ⟨456, true, (57913/250000)⟩, ⟨368, true, (38217/250000)⟩, ⟨179, true, (41201/200000)⟩, ⟨169, true, (123879/1000000)⟩, ⟨69, true, (49697/500000)⟩, ⟨236, true, (147399/1000000)⟩, ⟨679, true, (3141/20000)⟩, ⟨137, false, (3167/8000)⟩, ⟨356, true, (413367/1000000)⟩, ⟨135, false, (43077/50000)⟩, ⟨248, true, (20857/125000)⟩, ⟨345, true, (6923/50000)⟩, ⟨15, true, (363/2500)⟩, ⟨359, true, (84401/250000)⟩, ⟨135, true, (556011/1000000)⟩, ⟨289, true, (221259/500000)⟩, ⟨123, true, (81983/250000)⟩, ⟨57, true, (340341/1000000)⟩, ⟨13, true, (90149/250000)⟩, ⟨356, false, (121231/200000)⟩, ⟨29, true, (284161/1000000)⟩, ⟨479, true, (28991/200000)⟩, ⟨139, true, (283359/1000000)⟩, ⟨137, true, (204909/1000000)⟩, ⟨347, true, (24361/200000)⟩, ⟨567, true, (154341/1000000)⟩, ⟨78, true, (172909/1000000)⟩, ⟨38, true, (28753/200000)⟩, ⟨578, true, (131431/1000000)⟩, ⟨146, true, (236809/1000000)⟩, ⟨59, true, (68149/500000)⟩, ⟨36, true, (43649/250000)⟩, ⟨468, true, (10283/31250)⟩, ⟨129, true, (77201/250000)⟩, ⟨235, true, (341249/1000000)⟩, ⟨24, true, (84789/250000)⟩, ⟨124, true, (14313/20000)⟩, ⟨35, true, (93327/125000)⟩, ⟨367, true, (73383/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (6640522479/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 40, 42, 43, 44, 48, 50, 52, 55, 61, 62, 65, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [46, 26, 73, 29, 91, 40, 25], ⟨27, true, (155831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 27, 74, 30, 22, 42, 39], ⟨127, true, (18203/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 28, 75, 31, 76, 36, 10], ⟨167, true, (23263/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [27, 33, 46, 78, 79, 74, 40], ⟨478, true, (129217/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [49, 70, 37, 72, 43, 25, 87], ⟨237, true, (79689/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 71, 38, 73, 18, 79, 11], ⟨367, true, (74327/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 7, 39, 36, 48, 42, 38], ⟨37, true, (32289/125000)⟩⟩, ⟨.polynomial 57, [91, 1], ⟨35, true, (93563/125000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (93563/125000)⟩, ⟨37, true, (32289/125000)⟩, ⟨367, true, (74327/500000)⟩, ⟨237, true, (79689/500000)⟩, ⟨478, true, (129217/1000000)⟩, ⟨167, true, (23263/200000)⟩, ⟨127, true, (18203/50000)⟩, ⟨27, true, (155831/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [92, 9], ⟨58, true, (711087/1000000)⟩⟩, ⟨.polynomial 59, [93, 10], ⟨89, true, (711087/1000000)⟩⟩, ⟨.polynomial 60, [79, 7], ⟨124, true, (143233/200000)⟩⟩, ⟨.polynomial 0, [10, 99, 93], ⟨24, true, (341831/1000000)⟩⟩, ⟨.polynomial 62, [74, 5, 87], ⟨57, false, (522439/1000000)⟩⟩, ⟨.polynomial 1, [102, 100, 18], ⟨45, true, (104413/250000)⟩⟩, ⟨.polynomial 63, [102, 45, 10], ⟨48, true, (197563/500000)⟩⟩, ⟨.polynomial 91, [101, 99, 12], ⟨17, true, (60463/200000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (60463/200000)⟩, ⟨48, true, (197563/500000)⟩, ⟨45, true, (104413/250000)⟩, ⟨57, false, (522439/1000000)⟩, ⟨24, true, (341831/1000000)⟩, ⟨124, true, (143233/200000)⟩, ⟨89, true, (711087/1000000)⟩, ⟨58, true, (711087/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [100, 25, 27], ⟨79, true, (87361/250000)⟩⟩, ⟨.polynomial 66, [12, 97, 92], ⟨235, true, (172689/500000)⟩⟩, ⟨.polynomial 67, [28, 97, 92], ⟨123, true, (333399/1000000)⟩⟩, ⟨.polynomial 68, [101, 99, 23], ⟨245, true, (12503/40000)⟩⟩, ⟨.polynomial 69, [99, 98, 28], ⟨129, true, (309879/1000000)⟩⟩, ⟨.polynomial 71, [21, 94, 86], ⟨389, true, (76021/250000)⟩⟩, ⟨.polynomial 72, [91, 18, 23], ⟨468, true, (166727/500000)⟩⟩, ⟨.polynomial 73, [89, 30, 88], ⟨189, true, (78401/200000)⟩⟩]
def state33 : List Endpoint := [⟨189, true, (78401/200000)⟩, ⟨468, true, (166727/500000)⟩, ⟨389, true, (76021/250000)⟩, ⟨129, true, (309879/1000000)⟩, ⟨245, true, (12503/40000)⟩, ⟨123, true, (333399/1000000)⟩, ⟨235, true, (172689/500000)⟩, ⟨79, true, (87361/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [115, 15, 114, 56, 86], ⟨28, true, (130317/1000000)⟩⟩, ⟨.polynomial 97, [13, 112, 115, 114, 83], ⟨26, true, (46549/500000)⟩⟩, ⟨.polynomial 74, [18, 110, 19, 113, 13], ⟨36, true, (22403/125000)⟩⟩, ⟨.polynomial 92, [114, 58, 18, 111, 14], ⟨68, true, (157361/1000000)⟩⟩, ⟨.polynomial 75, [115, 18, 63, 0, 85], ⟨69, true, (50011/500000)⟩⟩, ⟨.polynomial 76, [10, 44, 112, 18, 79], ⟨234, true, (86253/500000)⟩⟩, ⟨.polynomial 77, [11, 50, 113, 9, 80], ⟨239, true, (248887/1000000)⟩⟩, ⟨.polynomial 7, [23, 107, 63, 47, 94], ⟨358, true, (5527/50000)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (5527/50000)⟩, ⟨239, true, (248887/1000000)⟩, ⟨234, true, (86253/500000)⟩, ⟨69, true, (50011/500000)⟩, ⟨68, true, (157361/1000000)⟩, ⟨36, true, (22403/125000)⟩, ⟨26, true, (46549/500000)⟩, ⟨28, true, (130317/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [24, 99, 49, 50, 46], ⟨59, true, (4303/31250)⟩⟩, ⟨.polynomial 98, [15, 100, 114, 51, 47], ⟨259, true, (208313/1000000)⟩⟩, ⟨.polynomial 14, [23, 108, 113, 111, 88], ⟨146, true, (236907/1000000)⟩⟩, ⟨.polynomial 78, [57, 35, 66, 110, 95], ⟨578, true, (136153/1000000)⟩⟩, ⟨.polynomial 18, [58, 109, 19, 111, 96], ⟨579, true, (77611/500000)⟩⟩, ⟨.polynomial 21, [12, 15, 27, 120, 85], ⟨38, true, (28939/200000)⟩⟩, ⟨.polynomial 99, [40, 129, 116, 30, 4, 11, 97], ⟨256, true, (146709/1000000)⟩⟩, ⟨.polynomial 93, [106, 34, 66, 119, 57, 37, 53], ⟨279, true, (47613/250000)⟩⟩]
def state35 : List Endpoint := [⟨279, true, (47613/250000)⟩, ⟨256, true, (146709/1000000)⟩, ⟨38, true, (28939/200000)⟩, ⟨579, true, (77611/500000)⟩, ⟨578, true, (136153/1000000)⟩, ⟨146, true, (236907/1000000)⟩, ⟨259, true, (208313/1000000)⟩, ⟨59, true, (4303/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨279, true, (47613/250000)⟩, ⟨256, true, (146709/1000000)⟩, ⟨38, true, (28939/200000)⟩, ⟨579, true, (77611/500000)⟩, ⟨578, true, (136153/1000000)⟩, ⟨146, true, (236907/1000000)⟩, ⟨59, true, (4303/31250)⟩, ⟨358, true, (5527/50000)⟩, ⟨239, true, (248887/1000000)⟩, ⟨234, true, (86253/500000)⟩, ⟨69, true, (50011/500000)⟩, ⟨68, true, (157361/1000000)⟩, ⟨36, true, (22403/125000)⟩, ⟨26, true, (46549/500000)⟩, ⟨189, true, (78401/200000)⟩, ⟨468, true, (166727/500000)⟩, ⟨389, true, (76021/250000)⟩, ⟨129, true, (309879/1000000)⟩, ⟨245, true, (12503/40000)⟩, ⟨123, true, (333399/1000000)⟩, ⟨235, true, (172689/500000)⟩, ⟨79, true, (87361/250000)⟩, ⟨17, true, (60463/200000)⟩, ⟨48, true, (197563/500000)⟩, ⟨45, true, (104413/250000)⟩, ⟨57, false, (522439/1000000)⟩, ⟨24, true, (341831/1000000)⟩, ⟨124, true, (143233/200000)⟩, ⟨89, true, (711087/1000000)⟩, ⟨58, true, (711087/1000000)⟩, ⟨35, true, (93563/125000)⟩, ⟨37, true, (32289/125000)⟩, ⟨367, true, (74327/500000)⟩, ⟨237, true, (79689/500000)⟩, ⟨478, true, (129217/1000000)⟩, ⟨127, true, (18203/50000)⟩, ⟨378, true, (29521/250000)⟩, ⟨678, true, (111237/1000000)⟩, ⟨246, false, (501721/1000000)⟩, ⟨456, true, (57913/250000)⟩, ⟨179, true, (41201/200000)⟩, ⟨679, true, (3141/20000)⟩, ⟨137, false, (3167/8000)⟩, ⟨135, true, (556011/1000000)⟩, ⟨57, true, (340341/1000000)⟩, ⟨13, true, (90149/250000)⟩, ⟨356, false, (121231/200000)⟩, ⟨137, true, (204909/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨278, false, (313696330077/1000000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 43, 45, 47, 51, 52, 59, 62, 63, 64, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [88, 7, 37, 30, 11, 79, 46], ⟨78, true, (89231/500000)⟩⟩, ⟨.polynomial 100, [27, 48, 87, 46, 93, 20, 52], ⟨27, true, (9769/62500)⟩⟩, ⟨.polynomial 31, [93, 49, 90, 45, 46, 80, 67], ⟨567, true, (79561/500000)⟩⟩, ⟨.polynomial 81, [27, 39, 78, 34, 26, 82, 64], ⟨347, true, (125729/1000000)⟩⟩, ⟨.polynomial 32, [89, 81, 75, 37, 21, 83, 46], ⟨259, true, (212773/1000000)⟩⟩, ⟨.polynomial 82, [92, 45, 21, 40, 13, 75, 57], ⟨137, true, (104671/500000)⟩⟩, ⟨.polynomial 36, [15, 76, 33, 42, 25, 40, 57], ⟨278, true, (166879/1000000)⟩⟩, ⟨.polynomial 37, [26, 76, 24, 43, 15, 77, 60], ⟨139, true, (144637/500000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (144637/500000)⟩, ⟨278, true, (166879/1000000)⟩, ⟨137, true, (104671/500000)⟩, ⟨259, true, (212773/1000000)⟩, ⟨347, true, (125729/1000000)⟩, ⟨567, true, (79561/500000)⟩, ⟨27, true, (9769/62500)⟩, ⟨78, true, (89231/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [32, 77, 83, 29, 31, 11, 69], ⟨479, true, (151523/1000000)⟩⟩, ⟨.polynomial 101, [7, 101, 95], ⟨24, true, (10697/31250)⟩⟩, ⟨.polynomial 102, [23, 101, 11], ⟨25, true, (332807/1000000)⟩⟩, ⟨.polynomial 84, [24, 21, 93], ⟨29, true, (7153/25000)⟩⟩, ⟨.polynomial 94, [78, 24, 103], ⟨356, false, (601527/1000000)⟩⟩, ⟨.polynomial 86, [25, 103, 91], ⟨13, true, (45653/125000)⟩⟩, ⟨.polynomial 42, [105, 102, 11], ⟨57, true, (172561/500000)⟩⟩, ⟨.polynomial 44, [103, 25, 56], ⟨79, true, (43759/125000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (43759/125000)⟩, ⟨57, true, (172561/500000)⟩, ⟨13, true, (45653/125000)⟩, ⟨356, false, (601527/1000000)⟩, ⟨29, true, (7153/25000)⟩, ⟨25, true, (332807/1000000)⟩, ⟨24, true, (10697/31250)⟩, ⟨479, true, (151523/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 103, [15, 76, 85], ⟨79, false, (18879/31250)⟩⟩, ⟨.polynomial 95, [10, 17, 86], ⟨289, true, (450331/1000000)⟩⟩, ⟨.polynomial 87, [97, 12, 90], ⟨135, true, (140111/250000)⟩⟩, ⟨.polynomial 50, [98, 96, 22], ⟨359, true, (170611/500000)⟩⟩, ⟨.polynomial 88, [17, 24, 57], ⟨568, true, (25407/62500)⟩⟩, ⟨.polynomial 96, [43, 46], ⟨15, true, (36981/250000)⟩⟩, ⟨.polynomial 89, [40, 81], ⟨345, true, (69523/500000)⟩⟩, ⟨.polynomial 54, [38, 61], ⟨248, true, (84957/500000)⟩⟩]
def state38 : List Endpoint := [⟨248, true, (84957/500000)⟩, ⟨345, true, (69523/500000)⟩, ⟨15, true, (36981/250000)⟩, ⟨568, true, (25407/62500)⟩, ⟨359, true, (170611/500000)⟩, ⟨135, true, (140111/250000)⟩, ⟨289, true, (450331/1000000)⟩, ⟨79, false, (18879/31250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 90, [1], ⟨135, false, (430477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 107, 35, 38, 55, 45, 5], ⟨356, true, (416781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [92, 105, 11, 57, 12, 1], ⟨137, false, (48797/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [92, 105, 117, 39, 11, 104, 67], ⟨679, true, (161611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [93, 106, 118, 40, 56, 44, 42], ⟨689, true, (193687/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [91, 68, 120, 122, 19, 18], ⟨26, true, (93271/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [55, 27, 118, 121, 59, 29], ⟨68, true, (158349/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [56, 28, 119, 122, 125, 51, 64], ⟨236, true, (74871/500000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (74871/500000)⟩, ⟨68, true, (158349/1000000)⟩, ⟨26, true, (93271/1000000)⟩, ⟨689, true, (193687/500000)⟩, ⟨679, true, (161611/1000000)⟩, ⟨137, false, (48797/125000)⟩, ⟨356, true, (416781/1000000)⟩, ⟨135, false, (430477/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [57, 29, 120, 123, 95, 12, 109], ⟨369, false, (458031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [94, 12, 2, 124, 39, 61], ⟨69, true, (100429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [95, 13, 3, 125, 123, 105, 48], ⟨169, true, (62379/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [96, 39, 34, 20, 124, 106, 49], ⟨179, true, (42171/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [19, 8, 2, 124, 38, 72, 52], ⟨368, true, (30767/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [97, 8, 3, 6, 61, 112, 111], ⟨456, true, (23663/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [98, 107, 22, 37, 62, 113, 112], ⟨457, true, (63741/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [97, 117, 122, 7, 48, 96], ⟨246, false, (125183/250000)⟩⟩]
def state40 : List Endpoint := [⟨246, false, (125183/250000)⟩, ⟨457, true, (63741/500000)⟩, ⟨456, true, (23663/100000)⟩, ⟨368, true, (30767/200000)⟩, ⟨179, true, (42171/200000)⟩, ⟨169, true, (62379/500000)⟩, ⟨69, true, (100429/1000000)⟩, ⟨369, false, (458031/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨246, false, (125183/250000)⟩, ⟨457, true, (63741/500000)⟩, ⟨456, true, (23663/100000)⟩, ⟨368, true, (30767/200000)⟩, ⟨179, true, (42171/200000)⟩, ⟨169, true, (62379/500000)⟩, ⟨69, true, (100429/1000000)⟩, ⟨369, false, (458031/1000000)⟩, ⟨236, true, (74871/500000)⟩, ⟨26, true, (93271/1000000)⟩, ⟨679, true, (161611/1000000)⟩, ⟨137, false, (48797/125000)⟩, ⟨356, true, (416781/1000000)⟩, ⟨135, false, (430477/500000)⟩, ⟨248, true, (84957/500000)⟩, ⟨345, true, (69523/500000)⟩, ⟨15, true, (36981/250000)⟩, ⟨359, true, (170611/500000)⟩, ⟨135, true, (140111/250000)⟩, ⟨289, true, (450331/1000000)⟩, ⟨57, true, (172561/500000)⟩, ⟨13, true, (45653/125000)⟩, ⟨356, false, (601527/1000000)⟩, ⟨29, true, (7153/25000)⟩, ⟨24, true, (10697/31250)⟩, ⟨479, true, (151523/1000000)⟩, ⟨139, true, (144637/500000)⟩, ⟨278, true, (166879/1000000)⟩, ⟨137, true, (104671/500000)⟩, ⟨259, true, (212773/1000000)⟩, ⟨347, true, (125729/1000000)⟩, ⟨567, true, (79561/500000)⟩, ⟨78, true, (89231/500000)⟩, ⟨279, true, (47613/250000)⟩, ⟨256, true, (146709/1000000)⟩, ⟨38, true, (28939/200000)⟩, ⟨578, true, (136153/1000000)⟩, ⟨146, true, (236907/1000000)⟩, ⟨59, true, (4303/31250)⟩, ⟨36, true, (22403/125000)⟩, ⟨468, true, (166727/500000)⟩, ⟨389, true, (76021/250000)⟩, ⟨129, true, (309879/1000000)⟩, ⟨123, true, (333399/1000000)⟩, ⟨235, true, (172689/500000)⟩, ⟨124, true, (143233/200000)⟩, ⟨35, true, (93563/125000)⟩, ⟨367, true, (74327/500000)⟩, ⟨378, true, (29521/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (138953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 46, 52, 55, 56, 57, 59, 60, 67, 70, 72, 76, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 78, 83, 8, 29, 17, 71], ⟨569, true, (32597/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 79, 84, 9, 28, 49, 71], ⟨678, true, (5591/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 27, 35, 88, 89, 82, 43], ⟨378, true, (118121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [54, 28, 80, 33, 97, 27, 26], ⟨27, true, (78793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 29, 81, 34, 47, 49, 46], ⟨127, true, (18307/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 30, 82, 35, 83, 42, 10], ⟨167, true, (116643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [28, 37, 53, 85, 86, 81, 46], ⟨478, true, (5207/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 77, 43, 79, 51, 50, 94], ⟨237, true, (16213/100000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (16213/100000)⟩, ⟨478, true, (5207/40000)⟩, ⟨167, true, (116643/1000000)⟩, ⟨127, true, (18307/50000)⟩, ⟨27, true, (78793/500000)⟩, ⟨378, true, (118121/1000000)⟩, ⟨678, true, (5591/50000)⟩, ⟨569, true, (32597/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 78, 44, 80, 20, 86, 11], ⟨367, true, (18669/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [58, 7, 45, 40, 55, 48, 44], ⟨37, true, (130513/500000)⟩⟩, ⟨.polynomial 57, [98, 1], ⟨35, true, (374601/500000)⟩⟩, ⟨.polynomial 58, [99, 9], ⟨58, true, (71167/100000)⟩⟩, ⟨.polynomial 59, [100, 10], ⟨89, true, (71167/100000)⟩⟩, ⟨.polynomial 60, [86, 7], ⟨124, true, (716493/1000000)⟩⟩, ⟨.polynomial 0, [10, 106, 100], ⟨24, true, (171793/500000)⟩⟩, ⟨.polynomial 104, [24, 106, 49], ⟨25, true, (16649/50000)⟩⟩]
def state42 : List Endpoint := [⟨25, true, (16649/50000)⟩, ⟨24, true, (171793/500000)⟩, ⟨124, true, (716493/1000000)⟩, ⟨89, true, (71167/100000)⟩, ⟨58, true, (71167/100000)⟩, ⟨35, true, (374601/500000)⟩, ⟨37, true, (130513/500000)⟩, ⟨367, true, (18669/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 62, [82, 6, 95], ⟨57, false, (20789/40000)⟩⟩, ⟨.polynomial 1, [110, 108, 19], ⟨45, true, (42263/100000)⟩⟩, ⟨.polynomial 63, [110, 50, 11], ⟨48, true, (401637/1000000)⟩⟩, ⟨.polynomial 65, [107, 25, 29], ⟨79, true, (2219/6250)⟩⟩, ⟨.polynomial 66, [12, 104, 99], ⟨235, true, (34813/100000)⟩⟩, ⟨.polynomial 67, [29, 104, 99], ⟨123, true, (167871/500000)⟩⟩, ⟨.polynomial 68, [108, 106, 23], ⟨245, true, (156741/500000)⟩⟩, ⟨.polynomial 69, [106, 105, 28], ⟨129, true, (155379/500000)⟩⟩]
def state43 : List Endpoint := [⟨129, true, (155379/500000)⟩, ⟨245, true, (156741/500000)⟩, ⟨123, true, (167871/500000)⟩, ⟨235, true, (34813/100000)⟩, ⟨79, true, (2219/6250)⟩, ⟨48, true, (401637/1000000)⟩, ⟨45, true, (42263/100000)⟩, ⟨57, false, (20789/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 71, [21, 101, 93], ⟨389, true, (304121/1000000)⟩⟩, ⟨.polynomial 72, [98, 18, 23], ⟨468, true, (66999/200000)⟩⟩, ⟨.polynomial 73, [96, 30, 95], ⟨189, true, (79371/200000)⟩⟩, ⟨.polynomial 2, [121, 15, 11, 62, 93], ⟨28, true, (13089/100000)⟩⟩, ⟨.polynomial 97, [13, 119, 12, 121, 90], ⟨26, true, (2921/31250)⟩⟩, ⟨.polynomial 74, [18, 117, 19, 120, 12], ⟨36, true, (18077/100000)⟩⟩, ⟨.polynomial 92, [121, 62, 18, 118, 13], ⟨68, true, (1991/12500)⟩⟩, ⟨.polynomial 75, [122, 18, 69, 0, 92], ⟨69, true, (100637/1000000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (100637/1000000)⟩, ⟨68, true, (1991/12500)⟩, ⟨36, true, (18077/100000)⟩, ⟨26, true, (2921/31250)⟩, ⟨28, true, (13089/100000)⟩, ⟨189, true, (79371/200000)⟩, ⟨468, true, (66999/200000)⟩, ⟨389, true, (304121/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 76, [10, 46, 119, 18, 86], ⟨234, true, (3491/20000)⟩⟩, ⟨.polynomial 77, [11, 52, 120, 9, 87], ⟨239, true, (31771/125000)⟩⟩, ⟨.polynomial 7, [23, 114, 69, 49, 101], ⟨358, true, (27721/250000)⟩⟩, ⟨.polynomial 10, [24, 106, 51, 52, 48], ⟨59, true, (27911/200000)⟩⟩, ⟨.polynomial 14, [22, 114, 119, 117, 94], ⟨146, true, (23697/100000)⟩⟩, ⟨.polynomial 17, [23, 108, 13, 113, 92], ⟨149, true, (66977/500000)⟩⟩, ⟨.polynomial 78, [58, 35, 70, 117, 102], ⟨578, true, (347/2500)⟩⟩, ⟨.polynomial 18, [59, 116, 19, 118, 103], ⟨579, true, (157557/1000000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (157557/1000000)⟩, ⟨578, true, (347/2500)⟩, ⟨149, true, (66977/500000)⟩, ⟨146, true, (23697/100000)⟩, ⟨59, true, (27911/200000)⟩, ⟨358, true, (27721/250000)⟩, ⟨239, true, (31771/125000)⟩, ⟨234, true, (3491/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨579, true, (157557/1000000)⟩, ⟨578, true, (347/2500)⟩, ⟨149, true, (66977/500000)⟩, ⟨146, true, (23697/100000)⟩, ⟨59, true, (27911/200000)⟩, ⟨358, true, (27721/250000)⟩, ⟨239, true, (31771/125000)⟩, ⟨234, true, (3491/20000)⟩, ⟨69, true, (100637/1000000)⟩, ⟨68, true, (1991/12500)⟩, ⟨36, true, (18077/100000)⟩, ⟨26, true, (2921/31250)⟩, ⟨28, true, (13089/100000)⟩, ⟨189, true, (79371/200000)⟩, ⟨468, true, (66999/200000)⟩, ⟨389, true, (304121/1000000)⟩, ⟨129, true, (155379/500000)⟩, ⟨245, true, (156741/500000)⟩, ⟨123, true, (167871/500000)⟩, ⟨235, true, (34813/100000)⟩, ⟨79, true, (2219/6250)⟩, ⟨48, true, (401637/1000000)⟩, ⟨45, true, (42263/100000)⟩, ⟨57, false, (20789/40000)⟩, ⟨24, true, (171793/500000)⟩, ⟨124, true, (716493/1000000)⟩, ⟨89, true, (71167/100000)⟩, ⟨58, true, (71167/100000)⟩, ⟨35, true, (374601/500000)⟩, ⟨37, true, (130513/500000)⟩, ⟨367, true, (18669/125000)⟩, ⟨237, true, (16213/100000)⟩, ⟨478, true, (5207/40000)⟩, ⟨127, true, (18307/50000)⟩, ⟨378, true, (118121/1000000)⟩, ⟨678, true, (5591/50000)⟩, ⟨569, true, (32597/200000)⟩, ⟨246, false, (125183/250000)⟩, ⟨456, true, (23663/100000)⟩, ⟨179, true, (42171/200000)⟩, ⟨369, false, (458031/1000000)⟩, ⟨679, true, (161611/1000000)⟩, ⟨137, false, (48797/125000)⟩, ⟨356, true, (416781/1000000)⟩, ⟨135, false, (430477/500000)⟩, ⟨359, true, (170611/500000)⟩, ⟨135, true, (140111/250000)⟩, ⟨57, true, (172561/500000)⟩, ⟨13, true, (45653/125000)⟩, ⟨356, false, (601527/1000000)⟩, ⟨139, true, (144637/500000)⟩, ⟨137, true, (104671/500000)⟩, ⟨259, true, (212773/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 42, 44, 47, 50, 51, 52, 53, 57, 58, 60, 61, 62, 66, 68, 69, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 21, [12, 15, 26, 90, 57], ⟨38, true, (72507/500000)⟩⟩, ⟨.polynomial 99, [37, 98, 86, 29, 53, 11, 68], ⟨256, true, (927/6250)⟩⟩, ⟨.polynomial 93, [77, 33, 52, 89, 47, 35, 46], ⟨279, true, (12117/62500)⟩⟩, ⟨.polynomial 80, [94, 8, 38, 31, 12, 85, 52], ⟨78, true, (2263/12500)⟩⟩, ⟨.polynomial 100, [28, 55, 93, 52, 99, 22, 60], ⟨27, true, (39811/250000)⟩⟩, ⟨.polynomial 31, [99, 56, 96, 51, 52, 86, 74], ⟨567, true, (80547/500000)⟩⟩, ⟨.polynomial 105, [81, 16, 98, 49, 10, 87, 46], ⟨15, true, (4677/31250)⟩⟩, ⟨.polynomial 81, [29, 41, 86, 36, 28, 89, 72], ⟨347, true, (63699/500000)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (63699/500000)⟩, ⟨15, true, (4677/31250)⟩, ⟨567, true, (80547/500000)⟩, ⟨27, true, (39811/250000)⟩, ⟨78, true, (2263/12500)⟩, ⟨279, true, (12117/62500)⟩, ⟨256, true, (927/6250)⟩, ⟨38, true, (72507/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [96, 88, 83, 39, 24, 90, 50], ⟨259, true, (43327/200000)⟩⟩, ⟨.polynomial 82, [99, 48, 24, 42, 15, 83, 66], ⟨137, true, (42303/200000)⟩⟩, ⟨.polynomial 36, [17, 84, 35, 44, 28, 42, 66], ⟨278, true, (167901/1000000)⟩⟩, ⟨.polynomial 38, [33, 84, 90, 31, 32, 11, 76], ⟨479, true, (154871/1000000)⟩⟩, ⟨.polynomial 101, [7, 107, 101], ⟨24, true, (86311/250000)⟩⟩, ⟨.polynomial 102, [24, 107, 11], ⟨25, true, (41849/125000)⟩⟩, ⟨.polynomial 94, [84, 24, 108], ⟨356, false, (599981/1000000)⟩⟩, ⟨.polynomial 86, [25, 108, 96], ⟨13, true, (36677/100000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (36677/100000)⟩, ⟨356, false, (599981/1000000)⟩, ⟨25, true, (41849/125000)⟩, ⟨24, true, (86311/250000)⟩, ⟨479, true, (154871/1000000)⟩, ⟨278, true, (167901/1000000)⟩, ⟨137, true, (42303/200000)⟩, ⟨259, true, (43327/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [110, 107, 10], ⟨57, true, (173547/500000)⟩⟩, ⟨.polynomial 44, [108, 25, 58], ⟨79, true, (22203/62500)⟩⟩, ⟨.polynomial 103, [14, 82, 91], ⟨79, false, (12031/20000)⟩⟩, ⟨.polynomial 95, [8, 16, 92], ⟨289, true, (454773/1000000)⟩⟩, ⟨.polynomial 87, [102, 10, 96], ⟨135, true, (562617/1000000)⟩⟩, ⟨.polynomial 50, [103, 101, 21], ⟨359, true, (343557/1000000)⟩⟩, ⟨.polynomial 88, [16, 23, 57], ⟨568, true, (205857/500000)⟩⟩, ⟨.polynomial 89, [40, 86], ⟨345, true, (2789/20000)⟩⟩]
def state48 : List Endpoint := [⟨345, true, (2789/20000)⟩, ⟨568, true, (205857/500000)⟩, ⟨359, true, (343557/1000000)⟩, ⟨135, true, (562617/1000000)⟩, ⟨289, true, (454773/1000000)⟩, ⟨79, false, (12031/20000)⟩, ⟨79, true, (22203/62500)⟩, ⟨57, true, (173547/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [38, 61], ⟨248, true, (171023/1000000)⟩⟩, ⟨.polynomial 90, [1], ⟨135, false, (17211/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [98, 111, 34, 37, 54, 45, 4], ⟨356, true, (52363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [97, 109, 10, 56, 11, 1], ⟨137, false, (388067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [97, 109, 121, 38, 10, 108, 67], ⟨679, true, (20499/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [98, 110, 122, 39, 55, 44, 42], ⟨689, true, (389053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [96, 68, 124, 126, 17, 16], ⟨26, true, (93951/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [54, 25, 122, 125, 58, 27], ⟨68, true, (79871/500000)⟩⟩]
def state49 : List Endpoint := [⟨68, true, (79871/500000)⟩, ⟨26, true, (93951/1000000)⟩, ⟨689, true, (389053/1000000)⟩, ⟨679, true, (20499/125000)⟩, ⟨137, false, (388067/1000000)⟩, ⟨356, true, (52363/125000)⟩, ⟨135, false, (17211/20000)⟩, ⟨248, true, (171023/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨68, true, (79871/500000)⟩, ⟨26, true, (93951/1000000)⟩, ⟨689, true, (389053/1000000)⟩, ⟨679, true, (20499/125000)⟩, ⟨137, false, (388067/1000000)⟩, ⟨356, true, (52363/125000)⟩, ⟨135, false, (17211/20000)⟩, ⟨248, true, (171023/1000000)⟩, ⟨345, true, (2789/20000)⟩, ⟨568, true, (205857/500000)⟩, ⟨359, true, (343557/1000000)⟩, ⟨135, true, (562617/1000000)⟩, ⟨289, true, (454773/1000000)⟩, ⟨79, false, (12031/20000)⟩, ⟨79, true, (22203/62500)⟩, ⟨57, true, (173547/500000)⟩, ⟨13, true, (36677/100000)⟩, ⟨356, false, (599981/1000000)⟩, ⟨24, true, (86311/250000)⟩, ⟨479, true, (154871/1000000)⟩, ⟨278, true, (167901/1000000)⟩, ⟨137, true, (42303/200000)⟩, ⟨259, true, (43327/200000)⟩, ⟨347, true, (63699/500000)⟩, ⟨15, true, (4677/31250)⟩, ⟨567, true, (80547/500000)⟩, ⟨78, true, (2263/12500)⟩, ⟨279, true, (12117/62500)⟩, ⟨256, true, (927/6250)⟩, ⟨38, true, (72507/500000)⟩, ⟨578, true, (347/2500)⟩, ⟨149, true, (66977/500000)⟩, ⟨146, true, (23697/100000)⟩, ⟨59, true, (27911/200000)⟩, ⟨234, true, (3491/20000)⟩, ⟨36, true, (18077/100000)⟩, ⟨189, true, (79371/200000)⟩, ⟨468, true, (66999/200000)⟩, ⟨389, true, (304121/1000000)⟩, ⟨129, true, (155379/500000)⟩, ⟨123, true, (167871/500000)⟩, ⟨235, true, (34813/100000)⟩, ⟨45, true, (42263/100000)⟩, ⟨57, false, (20789/40000)⟩, ⟨124, true, (716493/1000000)⟩, ⟨89, true, (71167/100000)⟩, ⟨35, true, (374601/500000)⟩, ⟨367, true, (18669/125000)⟩, ⟨237, true, (16213/100000)⟩, ⟨378, true, (118121/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 39, 42, 45, 46, 47, 48, 50, 51, 54, 55, 57, 58, 60, 62, 63, 66, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [43, 25, 88, 91, 94, 41, 48], ⟨236, true, (151023/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [44, 26, 89, 92, 65, 11, 78], ⟨369, false, (28479/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [64, 11, 2, 93, 35, 47], ⟨69, true, (101049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 12, 3, 94, 92, 75, 39], ⟨169, true, (125273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 34, 30, 19, 93, 76, 40], ⟨179, true, (213451/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [18, 8, 2, 93, 34, 54, 43], ⟨368, true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 8, 3, 6, 48, 82, 81], ⟨456, true, (47893/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [68, 77, 21, 33, 49, 83, 82], ⟨457, true, (128011/1000000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (128011/1000000)⟩, ⟨456, true, (47893/200000)⟩, ⟨368, true, (4819/31250)⟩, ⟨179, true, (213451/1000000)⟩, ⟨169, true, (125273/1000000)⟩, ⟨69, true, (101049/1000000)⟩, ⟨369, false, (28479/62500)⟩, ⟨236, true, (151023/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [67, 86, 91, 7, 42, 66], ⟨246, false, (62543/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [68, 87, 92, 8, 31, 19, 81], ⟨569, true, (164163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 88, 93, 9, 30, 59, 81], ⟨678, true, (56011/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 30, 38, 97, 98, 91, 49], ⟨378, true, (59063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 31, 89, 35, 52, 56, 51], ⟨127, true, (73473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 32, 90, 36, 91, 45, 9], ⟨167, true, (29203/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [31, 39, 61, 93, 94, 90, 51], ⟨478, true, (13051/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [66, 86, 45, 88, 56, 55, 102], ⟨237, true, (40907/250000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (40907/250000)⟩, ⟨478, true, (13051/100000)⟩, ⟨167, true, (29203/250000)⟩, ⟨127, true, (73473/200000)⟩, ⟨378, true, (59063/500000)⟩, ⟨678, true, (56011/500000)⟩, ⟨569, true, (164163/1000000)⟩, ⟨246, false, (62543/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 87, 46, 89, 21, 94, 10], ⟨367, true, (149713/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [67, 6, 47, 42, 63, 52, 46], ⟨37, true, (16377/62500)⟩⟩, ⟨.polynomial 57, [106, 1], ⟨35, true, (749563/1000000)⟩⟩, ⟨.polynomial 58, [107, 8], ⟨58, true, (11123/15625)⟩⟩, ⟨.polynomial 59, [108, 9], ⟨89, true, (11123/15625)⟩⟩, ⟨.polynomial 60, [95, 7], ⟨124, true, (358331/500000)⟩⟩, ⟨.polynomial 104, [23, 113, 50], ⟨25, true, (335271/1000000)⟩⟩, ⟨.polynomial 62, [90, 5, 102], ⟨57, false, (518719/1000000)⟩⟩]
def state52 : List Endpoint := [⟨57, false, (518719/1000000)⟩, ⟨25, true, (335271/1000000)⟩, ⟨124, true, (358331/500000)⟩, ⟨89, true, (11123/15625)⟩, ⟨58, true, (11123/15625)⟩, ⟨35, true, (749563/1000000)⟩, ⟨37, true, (16377/62500)⟩, ⟨367, true, (149713/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 1, [117, 115, 17], ⟨45, true, (85093/200000)⟩⟩, ⟨.polynomial 63, [117, 51, 10], ⟨48, true, (8091/20000)⟩⟩, ⟨.polynomial 65, [114, 23, 29], ⟨79, true, (358041/1000000)⟩⟩, ⟨.polynomial 66, [11, 111, 106], ⟨235, true, (87407/250000)⟩⟩, ⟨.polynomial 67, [27, 111, 106], ⟨123, true, (337023/1000000)⟩⟩, ⟨.polynomial 68, [115, 113, 21], ⟨245, true, (314011/1000000)⟩⟩, ⟨.polynomial 69, [113, 112, 26], ⟨129, true, (311273/1000000)⟩⟩, ⟨.polynomial 71, [19, 108, 101], ⟨389, true, (152063/500000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (152063/500000)⟩, ⟨129, true, (311273/1000000)⟩, ⟨245, true, (314011/1000000)⟩, ⟨123, true, (337023/1000000)⟩, ⟨235, true, (87407/250000)⟩, ⟨79, true, (358041/1000000)⟩, ⟨48, true, (8091/20000)⟩, ⟨45, true, (85093/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨389, true, (152063/500000)⟩, ⟨129, true, (311273/1000000)⟩, ⟨245, true, (314011/1000000)⟩, ⟨123, true, (337023/1000000)⟩, ⟨235, true, (87407/250000)⟩, ⟨79, true, (358041/1000000)⟩, ⟨48, true, (8091/20000)⟩, ⟨45, true, (85093/200000)⟩, ⟨57, false, (518719/1000000)⟩, ⟨25, true, (335271/1000000)⟩, ⟨124, true, (358331/500000)⟩, ⟨89, true, (11123/15625)⟩, ⟨58, true, (11123/15625)⟩, ⟨35, true, (749563/1000000)⟩, ⟨37, true, (16377/62500)⟩, ⟨367, true, (149713/1000000)⟩, ⟨237, true, (40907/250000)⟩, ⟨478, true, (13051/100000)⟩, ⟨127, true, (73473/200000)⟩, ⟨378, true, (59063/500000)⟩, ⟨678, true, (56011/500000)⟩, ⟨569, true, (164163/1000000)⟩, ⟨246, false, (62543/125000)⟩, ⟨456, true, (47893/200000)⟩, ⟨179, true, (213451/1000000)⟩, ⟨369, false, (28479/62500)⟩, ⟨679, true, (20499/125000)⟩, ⟨137, false, (388067/1000000)⟩, ⟨356, true, (52363/125000)⟩, ⟨135, false, (17211/20000)⟩, ⟨248, true, (171023/1000000)⟩, ⟨345, true, (2789/20000)⟩, ⟨359, true, (343557/1000000)⟩, ⟨135, true, (562617/1000000)⟩, ⟨289, true, (454773/1000000)⟩, ⟨57, true, (173547/500000)⟩, ⟨13, true, (36677/100000)⟩, ⟨356, false, (599981/1000000)⟩, ⟨24, true, (86311/250000)⟩, ⟨137, true, (42303/200000)⟩, ⟨259, true, (43327/200000)⟩, ⟨15, true, (4677/31250)⟩, ⟨78, true, (2263/12500)⟩, ⟨38, true, (72507/500000)⟩, ⟨149, true, (66977/500000)⟩, ⟨146, true, (23697/100000)⟩, ⟨59, true, (27911/200000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 27, 30, 35, 36, 37, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 53, 54, 56, 58, 61, 63, 64, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 72, [71, 17, 20], ⟨468, true, (83883/250000)⟩⟩, ⟨.polynomial 73, [69, 25, 68], ⟨189, true, (399451/1000000)⟩⟩, ⟨.polynomial 2, [93, 14, 11, 45, 66], ⟨28, true, (131413/1000000)⟩⟩, ⟨.polynomial 97, [41, 91, 12, 93, 63], ⟨26, true, (94017/1000000)⟩⟩, ⟨.polynomial 74, [17, 89, 18, 92, 12], ⟨36, true, (90683/500000)⟩⟩, ⟨.polynomial 92, [93, 47, 17, 90, 13], ⟨68, true, (20011/125000)⟩⟩, ⟨.polynomial 75, [94, 17, 52, 0, 65], ⟨69, true, (50563/500000)⟩⟩, ⟨.polynomial 76, [10, 37, 91, 17, 59], ⟨234, true, (175407/1000000)⟩⟩]
def state54 : List Endpoint := [⟨234, true, (175407/1000000)⟩, ⟨69, true, (50563/500000)⟩, ⟨68, true, (20011/125000)⟩, ⟨36, true, (90683/500000)⟩, ⟨26, true, (94017/1000000)⟩, ⟨28, true, (131413/1000000)⟩, ⟨189, true, (399451/1000000)⟩, ⟨468, true, (83883/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [11, 42, 92, 9, 60], ⟨239, true, (128581/500000)⟩⟩, ⟨.polynomial 7, [22, 86, 52, 40, 74], ⟨358, true, (111053/1000000)⟩⟩, ⟨.polynomial 106, [12, 54, 20, 82, 64], ⟨145, true, (1739/12500)⟩⟩, ⟨.polynomial 107, [21, 82, 94, 56, 33], ⟨147, true, (177253/1000000)⟩⟩, ⟨.polynomial 10, [25, 81, 53, 44, 41], ⟨59, true, (28151/200000)⟩⟩, ⟨.polynomial 14, [23, 88, 93, 91, 69], ⟨146, true, (118501/500000)⟩⟩, ⟨.polynomial 17, [24, 83, 15, 3, 67], ⟨149, true, (33531/250000)⟩⟩, ⟨.polynomial 78, [50, 34, 57, 91, 77], ⟨578, true, (34987/250000)⟩⟩]
def state55 : List Endpoint := [⟨578, true, (34987/250000)⟩, ⟨149, true, (33531/250000)⟩, ⟨146, true, (118501/500000)⟩, ⟨59, true, (28151/200000)⟩, ⟨147, true, (177253/1000000)⟩, ⟨145, true, (1739/12500)⟩, ⟨358, true, (111053/1000000)⟩, ⟨239, true, (128581/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 18, [51, 90, 21, 92, 78], ⟨579, true, (39669/250000)⟩⟩, ⟨.polynomial 21, [14, 17, 28, 101, 68], ⟨38, true, (72629/500000)⟩⟩, ⟨.polynomial 99, [39, 109, 97, 31, 58, 13, 79], ⟨256, true, (9343/62500)⟩⟩, ⟨.polynomial 80, [104, 9, 39, 32, 13, 95, 56], ⟨78, true, (90989/500000)⟩⟩, ⟨.polynomial 100, [58, 59, 103, 56, 109, 23, 70], ⟨27, true, (20103/125000)⟩⟩, ⟨.polynomial 31, [109, 60, 106, 54, 56, 96, 84], ⟨567, true, (162007/1000000)⟩⟩, ⟨.polynomial 105, [91, 17, 108, 50, 9, 97, 47], ⟨15, true, (151241/1000000)⟩⟩, ⟨.polynomial 81, [30, 42, 96, 37, 29, 99, 82], ⟨347, true, (128199/1000000)⟩⟩]
def state56 : List Endpoint := [⟨347, true, (128199/1000000)⟩, ⟨15, true, (151241/1000000)⟩, ⟨567, true, (162007/1000000)⟩, ⟨27, true, (20103/125000)⟩, ⟨78, true, (90989/500000)⟩, ⟨256, true, (9343/62500)⟩, ⟨38, true, (72629/500000)⟩, ⟨579, true, (39669/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 32, [106, 98, 93, 40, 25, 100, 51], ⟨259, true, (218407/1000000)⟩⟩, ⟨.polynomial 108, [17, 93, 102, 43, 109, 13, 52], ⟨248, true, (172553/1000000)⟩⟩, ⟨.polynomial 82, [110, 50, 26, 44, 17, 94, 77], ⟨137, true, (212739/1000000)⟩⟩, ⟨.polynomial 36, [19, 95, 37, 46, 30, 44, 77], ⟨278, true, (84173/500000)⟩⟩, ⟨.polynomial 38, [35, 95, 101, 33, 34, 11, 87], ⟨479, true, (39133/250000)⟩⟩, ⟨.polynomial 109, [33, 53, 111, 103, 32, 12, 58], ⟨279, true, (196033/1000000)⟩⟩, ⟨.polynomial 101, [9, 119, 113], ⟨24, true, (43353/125000)⟩⟩, ⟨.polynomial 102, [27, 119, 12], ⟨25, true, (67301/200000)⟩⟩]
def state57 : List Endpoint := [⟨25, true, (67301/200000)⟩, ⟨24, true, (43353/125000)⟩, ⟨279, true, (196033/1000000)⟩, ⟨479, true, (39133/250000)⟩, ⟨278, true, (84173/500000)⟩, ⟨137, true, (212739/1000000)⟩, ⟨248, true, (172553/1000000)⟩, ⟨259, true, (218407/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨25, true, (67301/200000)⟩, ⟨24, true, (43353/125000)⟩, ⟨279, true, (196033/1000000)⟩, ⟨479, true, (39133/250000)⟩, ⟨278, true, (84173/500000)⟩, ⟨137, true, (212739/1000000)⟩, ⟨248, true, (172553/1000000)⟩, ⟨259, true, (218407/1000000)⟩, ⟨347, true, (128199/1000000)⟩, ⟨15, true, (151241/1000000)⟩, ⟨567, true, (162007/1000000)⟩, ⟨78, true, (90989/500000)⟩, ⟨256, true, (9343/62500)⟩, ⟨38, true, (72629/500000)⟩, ⟨579, true, (39669/250000)⟩, ⟨578, true, (34987/250000)⟩, ⟨149, true, (33531/250000)⟩, ⟨146, true, (118501/500000)⟩, ⟨59, true, (28151/200000)⟩, ⟨145, true, (1739/12500)⟩, ⟨234, true, (175407/1000000)⟩, ⟨69, true, (50563/500000)⟩, ⟨36, true, (90683/500000)⟩, ⟨26, true, (94017/1000000)⟩, ⟨189, true, (399451/1000000)⟩, ⟨468, true, (83883/250000)⟩, ⟨389, true, (152063/500000)⟩, ⟨129, true, (311273/1000000)⟩, ⟨245, true, (314011/1000000)⟩, ⟨123, true, (337023/1000000)⟩, ⟨235, true, (87407/250000)⟩, ⟨45, true, (85093/200000)⟩, ⟨57, false, (518719/1000000)⟩, ⟨124, true, (358331/500000)⟩, ⟨89, true, (11123/15625)⟩, ⟨58, true, (11123/15625)⟩, ⟨35, true, (749563/1000000)⟩, ⟨37, true, (16377/62500)⟩, ⟨367, true, (149713/1000000)⟩, ⟨237, true, (40907/250000)⟩, ⟨378, true, (59063/500000)⟩, ⟨678, true, (56011/500000)⟩, ⟨456, true, (47893/200000)⟩, ⟨179, true, (213451/1000000)⟩, ⟨679, true, (20499/125000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 43, 44, 45, 46, 47, 48, 51, 52, 55, 56, 58, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [61, 22, 85], ⟨356, false, (119877/200000)⟩⟩, ⟨.polynomial 86, [23, 85, 73], ⟨13, true, (183683/500000)⟩⟩, ⟨.polynomial 42, [87, 84, 12], ⟨57, true, (348007/1000000)⟩⟩, ⟨.polynomial 44, [85, 24, 47], ⟨79, true, (179059/500000)⟩⟩, ⟨.polynomial 103, [15, 59, 68], ⟨79, false, (150153/250000)⟩⟩, ⟨.polynomial 95, [9, 7, 69], ⟨289, true, (457379/1000000)⟩⟩, ⟨.polynomial 87, [79, 11, 73], ⟨135, true, (563841/1000000)⟩⟩, ⟨.polynomial 50, [80, 78, 21], ⟨359, true, (86169/250000)⟩⟩]
def state58 : List Endpoint := [⟨359, true, (86169/250000)⟩, ⟨135, true, (563841/1000000)⟩, ⟨289, true, (457379/1000000)⟩, ⟨79, false, (150153/250000)⟩, ⟨79, true, (179059/500000)⟩, ⟨57, true, (348007/1000000)⟩, ⟨13, true, (183683/500000)⟩, ⟨356, false, (119877/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 88, [18, 23, 49], ⟨568, true, (413977/1000000)⟩⟩, ⟨.polynomial 89, [37, 63], ⟨345, true, (27937/200000)⟩⟩, ⟨.polynomial 110, [29], ⟨134, false, (10761/12500)⟩⟩, ⟨.polynomial 90, [1], ⟨135, false, (172063/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 88, 33, 35, 48, 42, 4], ⟨356, true, (104991/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [74, 86, 10, 50, 11, 1], ⟨137, false, (96747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 86, 98, 36, 10, 85, 57], ⟨679, true, (2582/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 87, 99, 37, 49, 41, 39], ⟨689, true, (194951/500000)⟩⟩]
def state59 : List Endpoint := [⟨689, true, (194951/500000)⟩, ⟨679, true, (2582/15625)⟩, ⟨137, false, (96747/250000)⟩, ⟨356, true, (104991/250000)⟩, ⟨135, false, (172063/200000)⟩, ⟨134, false, (10761/12500)⟩, ⟨345, true, (27937/200000)⟩, ⟨568, true, (413977/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [73, 58, 101, 103, 17, 16], ⟨26, true, (47203/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [49, 27, 99, 102, 52, 28], ⟨68, true, (2504/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [50, 28, 100, 103, 106, 48, 57], ⟨236, true, (151673/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [51, 29, 101, 104, 77, 11, 90], ⟨369, false, (90947/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [76, 11, 2, 105, 38, 54], ⟨69, true, (25343/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 12, 3, 106, 104, 87, 45], ⟨169, true, (125549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 37, 33, 19, 105, 88, 46], ⟨179, true, (537/2500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [18, 8, 2, 105, 36, 63, 49], ⟨368, true, (154391/1000000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (154391/1000000)⟩, ⟨179, true, (537/2500)⟩, ⟨169, true, (125549/1000000)⟩, ⟨69, true, (25343/250000)⟩, ⟨369, false, (90947/200000)⟩, ⟨236, true, (151673/1000000)⟩, ⟨68, true, (2504/15625)⟩, ⟨26, true, (47203/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [79, 8, 3, 6, 55, 94, 93], ⟨456, true, (241047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 89, 21, 36, 56, 95, 94], ⟨457, true, (16039/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [79, 98, 103, 7, 46, 78], ⟨246, false, (500181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 99, 104, 8, 34, 19, 93], ⟨569, true, (164713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [81, 100, 105, 9, 32, 68, 93], ⟨678, true, (112107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [76, 32, 100, 37, 58, 62, 56], ⟨127, true, (46007/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [77, 33, 101, 38, 102, 47, 8], ⟨167, true, (1169/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [30, 41, 69, 104, 105, 101, 56], ⟨478, true, (130631/1000000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (130631/1000000)⟩, ⟨167, true, (1169/10000)⟩, ⟨127, true, (46007/125000)⟩, ⟨678, true, (112107/1000000)⟩, ⟨569, true, (164713/1000000)⟩, ⟨246, false, (500181/1000000)⟩, ⟨457, true, (16039/125000)⟩, ⟨456, true, (241047/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [78, 97, 47, 99, 62, 61, 113], ⟨237, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [79, 98, 48, 100, 20, 105, 9], ⟨367, true, (37473/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [79, 5, 49, 44, 70, 56, 47], ⟨37, true, (10501/40000)⟩⟩, ⟨.polynomial 57, [117, 1], ⟨35, true, (374871/500000)⟩⟩, ⟨.polynomial 58, [118, 7], ⟨58, true, (711957/1000000)⟩⟩, ⟨.polynomial 59, [119, 8], ⟨89, true, (711957/1000000)⟩⟩, ⟨.polynomial 60, [106, 7], ⟨124, true, (2867/4000)⟩⟩, ⟨.polynomial 104, [22, 124, 51], ⟨25, true, (168447/500000)⟩⟩]
def state62 : List Endpoint := [⟨25, true, (168447/500000)⟩, ⟨124, true, (2867/4000)⟩, ⟨89, true, (711957/1000000)⟩, ⟨58, true, (711957/1000000)⟩, ⟨35, true, (374871/500000)⟩, ⟨37, true, (10501/40000)⟩, ⟨367, true, (37473/250000)⟩, ⟨237, true, (164363/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨25, true, (168447/500000)⟩, ⟨124, true, (2867/4000)⟩, ⟨89, true, (711957/1000000)⟩, ⟨58, true, (711957/1000000)⟩, ⟨35, true, (374871/500000)⟩, ⟨37, true, (10501/40000)⟩, ⟨367, true, (37473/250000)⟩, ⟨237, true, (164363/1000000)⟩, ⟨478, true, (130631/1000000)⟩, ⟨127, true, (46007/125000)⟩, ⟨678, true, (112107/1000000)⟩, ⟨569, true, (164713/1000000)⟩, ⟨246, false, (500181/1000000)⟩, ⟨457, true, (16039/125000)⟩, ⟨456, true, (241047/1000000)⟩, ⟨179, true, (537/2500)⟩, ⟨169, true, (125549/1000000)⟩, ⟨69, true, (25343/250000)⟩, ⟨369, false, (90947/200000)⟩, ⟨236, true, (151673/1000000)⟩, ⟨679, true, (2582/15625)⟩, ⟨137, false, (96747/250000)⟩, ⟨356, true, (104991/250000)⟩, ⟨135, false, (172063/200000)⟩, ⟨134, false, (10761/12500)⟩, ⟨345, true, (27937/200000)⟩, ⟨359, true, (86169/250000)⟩, ⟨135, true, (563841/1000000)⟩, ⟨289, true, (457379/1000000)⟩, ⟨57, true, (348007/1000000)⟩, ⟨13, true, (183683/500000)⟩, ⟨356, false, (119877/200000)⟩, ⟨24, true, (43353/125000)⟩, ⟨137, true, (212739/1000000)⟩, ⟨248, true, (172553/1000000)⟩, ⟨259, true, (218407/1000000)⟩, ⟨15, true, (151241/1000000)⟩, ⟨78, true, (90989/500000)⟩, ⟨38, true, (72629/500000)⟩, ⟨149, true, (33531/250000)⟩, ⟨146, true, (118501/500000)⟩, ⟨59, true, (28151/200000)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨125, false, (204947220089/250000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 41, 45, 46, 47, 49, 51, 53, 56, 57, 58, 66, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [60, 5, 72], ⟨57, false, (259113/500000)⟩⟩, ⟨.polynomial 1, [87, 85, 15], ⟨45, true, (427047/1000000)⟩⟩, ⟨.polynomial 63, [87, 39, 10], ⟨48, true, (405609/1000000)⟩⟩, ⟨.polynomial 65, [84, 20, 23], ⟨79, true, (17981/50000)⟩⟩, ⟨.polynomial 66, [11, 81, 76], ⟨235, true, (350363/1000000)⟩⟩, ⟨.polynomial 67, [24, 81, 76], ⟨123, true, (337673/1000000)⟩⟩, ⟨.polynomial 68, [85, 83, 19], ⟨245, true, (39289/125000)⟩⟩, ⟨.polynomial 69, [83, 82, 23], ⟨129, true, (311549/1000000)⟩⟩]
def state63 : List Endpoint := [⟨129, true, (311549/1000000)⟩, ⟨245, true, (39289/125000)⟩, ⟨123, true, (337673/1000000)⟩, ⟨235, true, (350363/1000000)⟩, ⟨79, true, (17981/50000)⟩, ⟨48, true, (405609/1000000)⟩, ⟨45, true, (427047/1000000)⟩, ⟨57, false, (259113/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 72, [75, 16, 18], ⟨468, true, (167869/500000)⟩⟩, ⟨.polynomial 73, [73, 24, 72], ⟨189, true, (501/1250)⟩⟩, ⟨.polynomial 2, [97, 13, 10, 48, 70], ⟨28, true, (65893/500000)⟩⟩, ⟨.polynomial 97, [43, 95, 11, 97, 67], ⟨26, true, (4723/50000)⟩⟩, ⟨.polynomial 74, [16, 93, 17, 96, 11], ⟨36, true, (181659/1000000)⟩⟩, ⟨.polynomial 92, [97, 50, 16, 94, 12], ⟨68, true, (20053/125000)⟩⟩, ⟨.polynomial 75, [98, 16, 55, 0, 69], ⟨69, true, (3169/31250)⟩⟩, ⟨.polynomial 76, [9, 49, 95, 16, 63], ⟨234, true, (35261/200000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (35261/200000)⟩, ⟨69, true, (3169/31250)⟩, ⟨68, true, (20053/125000)⟩, ⟨36, true, (181659/1000000)⟩, ⟨26, true, (4723/50000)⟩, ⟨28, true, (65893/500000)⟩, ⟨189, true, (501/1250)⟩, ⟨468, true, (167869/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 77, [10, 44, 96, 8, 64], ⟨239, true, (258857/1000000)⟩⟩, ⟨.polynomial 7, [21, 90, 55, 42, 78], ⟨358, true, (111157/1000000)⟩⟩, ⟨.polynomial 106, [11, 57, 19, 86, 68], ⟨145, true, (557/4000)⟩⟩, ⟨.polynomial 107, [20, 86, 98, 59, 31], ⟨147, true, (177333/1000000)⟩⟩, ⟨.polynomial 10, [24, 85, 56, 46, 43], ⟨59, true, (3541/25000)⟩⟩, ⟨.polynomial 14, [22, 92, 97, 95, 73], ⟨146, true, (118509/500000)⟩⟩, ⟨.polynomial 17, [23, 87, 14, 3, 71], ⟨149, true, (13423/100000)⟩⟩, ⟨.polynomial 78, [52, 66, 60, 95, 81], ⟨578, true, (7021/50000)⟩⟩]
def state65 : List Endpoint := [⟨578, true, (7021/50000)⟩, ⟨149, true, (13423/100000)⟩, ⟨146, true, (118509/500000)⟩, ⟨59, true, (3541/25000)⟩, ⟨147, true, (177333/1000000)⟩, ⟨145, true, (557/4000)⟩, ⟨358, true, (111157/1000000)⟩, ⟨239, true, (258857/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 18, [53, 94, 20, 96, 82], ⟨579, true, (159237/1000000)⟩⟩, ⟨.polynomial 21, [14, 67, 27, 105, 72], ⟨38, true, (9089/62500)⟩⟩, ⟨.polynomial 99, [37, 113, 101, 30, 61, 13, 83], ⟨256, true, (150033/1000000)⟩⟩, ⟨.polynomial 80, [108, 9, 37, 31, 13, 99, 58], ⟨78, true, (182367/1000000)⟩⟩, ⟨.polynomial 100, [60, 61, 107, 58, 113, 22, 52], ⟨27, true, (161871/1000000)⟩⟩, ⟨.polynomial 31, [113, 62, 110, 56, 58, 100, 88], ⟨567, true, (162493/1000000)⟩⟩, ⟨.polynomial 105, [95, 17, 112, 52, 9, 101, 48], ⟨15, true, (19001/125000)⟩⟩, ⟨.polynomial 81, [29, 74, 100, 36, 28, 103, 86], ⟨347, true, (64289/500000)⟩⟩]
def state66 : List Endpoint := [⟨347, true, (64289/500000)⟩, ⟨15, true, (19001/125000)⟩, ⟨567, true, (162493/1000000)⟩, ⟨27, true, (161871/1000000)⟩, ⟨78, true, (182367/1000000)⟩, ⟨256, true, (150033/1000000)⟩, ⟨38, true, (9089/62500)⟩, ⟨579, true, (159237/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 32, [110, 102, 97, 39, 24, 104, 53], ⟨259, true, (109629/500000)⟩⟩, ⟨.polynomial 108, [17, 97, 106, 42, 113, 13, 54], ⟨248, true, (34687/200000)⟩⟩, ⟨.polynomial 82, [114, 49, 76, 43, 17, 98, 81], ⟨137, true, (106707/500000)⟩⟩, ⟨.polynomial 36, [19, 99, 36, 78, 29, 43, 59], ⟨278, true, (84317/500000)⟩⟩, ⟨.polynomial 38, [34, 99, 105, 32, 33, 11, 91], ⟨479, true, (3933/25000)⟩⟩, ⟨.polynomial 109, [32, 52, 115, 107, 31, 12, 60], ⟨279, true, (98579/500000)⟩⟩, ⟨.polynomial 101, [9, 123, 117], ⟨24, true, (347871/1000000)⟩⟩, ⟨.polynomial 102, [27, 123, 12], ⟨25, true, (337493/1000000)⟩⟩]
def state67 : List Endpoint := [⟨25, true, (337493/1000000)⟩, ⟨24, true, (347871/1000000)⟩, ⟨279, true, (98579/500000)⟩, ⟨479, true, (3933/25000)⟩, ⟨278, true, (84317/500000)⟩, ⟨137, true, (106707/500000)⟩, ⟨248, true, (34687/200000)⟩, ⟨259, true, (109629/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨25, true, (337493/1000000)⟩, ⟨24, true, (347871/1000000)⟩, ⟨279, true, (98579/500000)⟩, ⟨479, true, (3933/25000)⟩, ⟨278, true, (84317/500000)⟩, ⟨137, true, (106707/500000)⟩, ⟨248, true, (34687/200000)⟩, ⟨259, true, (109629/500000)⟩, ⟨347, true, (64289/500000)⟩, ⟨15, true, (19001/125000)⟩, ⟨567, true, (162493/1000000)⟩, ⟨78, true, (182367/1000000)⟩, ⟨256, true, (150033/1000000)⟩, ⟨38, true, (9089/62500)⟩, ⟨579, true, (159237/1000000)⟩, ⟨578, true, (7021/50000)⟩, ⟨149, true, (13423/100000)⟩, ⟨146, true, (118509/500000)⟩, ⟨59, true, (3541/25000)⟩, ⟨145, true, (557/4000)⟩, ⟨234, true, (35261/200000)⟩, ⟨69, true, (3169/31250)⟩, ⟨36, true, (181659/1000000)⟩, ⟨26, true, (4723/50000)⟩, ⟨189, true, (501/1250)⟩, ⟨468, true, (167869/500000)⟩, ⟨129, true, (311549/1000000)⟩, ⟨245, true, (39289/125000)⟩, ⟨123, true, (337673/1000000)⟩, ⟨235, true, (350363/1000000)⟩, ⟨45, true, (427047/1000000)⟩, ⟨57, false, (259113/500000)⟩, ⟨124, true, (2867/4000)⟩, ⟨89, true, (711957/1000000)⟩, ⟨58, true, (711957/1000000)⟩, ⟨35, true, (374871/500000)⟩, ⟨37, true, (10501/40000)⟩, ⟨367, true, (37473/250000)⟩, ⟨237, true, (164363/1000000)⟩, ⟨678, true, (112107/1000000)⟩, ⟨456, true, (241047/1000000)⟩, ⟨179, true, (537/2500)⟩, ⟨679, true, (2582/15625)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 38, 39, 41, 42, 43, 44, 45, 46, 47, 50, 54, 55, 60, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 94, [60, 22, 84], ⟨356, false, (149773/250000)⟩⟩, ⟨.polynomial 86, [23, 84, 72], ⟨13, true, (367659/1000000)⟩⟩, ⟨.polynomial 42, [86, 83, 12], ⟨57, true, (348493/1000000)⟩⟩, ⟨.polynomial 44, [84, 24, 45], ⟨79, true, (44957/125000)⟩⟩, ⟨.polynomial 103, [15, 58, 67], ⟨79, false, (600223/1000000)⟩⟩, ⟨.polynomial 95, [9, 7, 68], ⟨289, true, (57349/125000)⟩⟩, ⟨.polynomial 87, [78, 11, 72], ⟨135, true, (141129/250000)⟩⟩, ⟨.polynomial 50, [79, 77, 21], ⟨359, true, (345237/1000000)⟩⟩]
def state68 : List Endpoint := [⟨359, true, (345237/1000000)⟩, ⟨135, true, (141129/250000)⟩, ⟨289, true, (57349/125000)⟩, ⟨79, false, (600223/1000000)⟩, ⟨79, true, (44957/125000)⟩, ⟨57, true, (348493/1000000)⟩, ⟨13, true, (367659/1000000)⟩, ⟨356, false, (149773/250000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 88, [18, 23, 47], ⟨568, true, (20751/50000)⟩⟩, ⟨.polynomial 89, [36, 62], ⟨345, true, (139819/1000000)⟩⟩, ⟨.polynomial 110, [29], ⟨134, false, (3443/4000)⟩⟩, ⟨.polynomial 90, [1], ⟨135, false, (860181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 87, 33, 35, 47, 41, 4], ⟨356, true, (105123/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [73, 85, 10, 49, 11, 1], ⟨137, false, (96603/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 85, 97, 36, 10, 84, 55], ⟨679, true, (82953/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 86, 98, 37, 48, 58, 39], ⟨689, true, (390339/1000000)⟩⟩]
def state69 : List Endpoint := [⟨689, true, (390339/1000000)⟩, ⟨679, true, (82953/500000)⟩, ⟨137, false, (96603/250000)⟩, ⟨356, true, (105123/250000)⟩, ⟨135, false, (860181/1000000)⟩, ⟨134, false, (3443/4000)⟩, ⟨345, true, (139819/1000000)⟩, ⟨568, true, (20751/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [72, 56, 100, 102, 17, 16], ⟨26, true, (94687/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [48, 27, 98, 101, 51, 28], ⟨68, true, (160493/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [49, 28, 99, 102, 105, 47, 56], ⟨236, true, (18999/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [50, 29, 100, 103, 76, 11, 89], ⟨369, false, (113569/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [75, 11, 2, 104, 38, 53], ⟨69, true, (50791/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [76, 12, 3, 105, 103, 86, 45], ⟨169, true, (31423/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [77, 37, 33, 19, 104, 87, 46], ⟨179, true, (215507/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [18, 8, 2, 104, 36, 67, 66], ⟨368, true, (15449/100000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (15449/100000)⟩, ⟨179, true, (215507/1000000)⟩, ⟨169, true, (31423/250000)⟩, ⟨69, true, (50791/500000)⟩, ⟨369, false, (113569/250000)⟩, ⟨236, true, (18999/125000)⟩, ⟨68, true, (160493/1000000)⟩, ⟨26, true, (94687/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 8, 3, 6, 54, 93, 92], ⟨456, true, (120959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [79, 88, 21, 36, 55, 94, 93], ⟨457, true, (803/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [78, 97, 102, 7, 46, 77], ⟨246, false, (50001/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [79, 98, 103, 8, 34, 19, 92], ⟨569, true, (82491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 99, 104, 9, 32, 72, 92], ⟨678, true, (56081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [76, 32, 99, 37, 57, 61, 55], ⟨127, true, (11513/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [77, 33, 100, 38, 101, 47, 8], ⟨167, true, (7309/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [30, 41, 68, 103, 104, 100, 56], ⟨478, true, (130681/1000000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (130681/1000000)⟩, ⟨167, true, (7309/62500)⟩, ⟨127, true, (11513/31250)⟩, ⟨678, true, (56081/500000)⟩, ⟨569, true, (82491/500000)⟩, ⟨246, false, (50001/100000)⟩, ⟨457, true, (803/6250)⟩, ⟨456, true, (120959/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨478, true, (130681/1000000)⟩, ⟨167, true, (7309/62500)⟩, ⟨127, true, (11513/31250)⟩, ⟨678, true, (56081/500000)⟩, ⟨569, true, (82491/500000)⟩, ⟨246, false, (50001/100000)⟩, ⟨457, true, (803/6250)⟩, ⟨456, true, (120959/500000)⟩, ⟨368, true, (15449/100000)⟩, ⟨179, true, (215507/1000000)⟩, ⟨169, true, (31423/250000)⟩, ⟨69, true, (50791/500000)⟩, ⟨369, false, (113569/250000)⟩, ⟨236, true, (18999/125000)⟩, ⟨26, true, (94687/1000000)⟩, ⟨679, true, (82953/500000)⟩, ⟨137, false, (96603/250000)⟩, ⟨356, true, (105123/250000)⟩, ⟨135, false, (860181/1000000)⟩, ⟨134, false, (3443/4000)⟩, ⟨345, true, (139819/1000000)⟩, ⟨359, true, (345237/1000000)⟩, ⟨135, true, (141129/250000)⟩, ⟨289, true, (57349/125000)⟩, ⟨57, true, (348493/1000000)⟩, ⟨13, true, (367659/1000000)⟩, ⟨356, false, (149773/250000)⟩, ⟨24, true, (347871/1000000)⟩, ⟨137, true, (106707/500000)⟩, ⟨248, true, (34687/200000)⟩, ⟨259, true, (109629/500000)⟩, ⟨15, true, (19001/125000)⟩, ⟨567, true, (162493/1000000)⟩, ⟨78, true, (182367/1000000)⟩, ⟨256, true, (150033/1000000)⟩, ⟨38, true, (9089/62500)⟩, ⟨578, true, (7021/50000)⟩, ⟨149, true, (13423/100000)⟩, ⟨146, true, (118509/500000)⟩, ⟨59, true, (3541/25000)⟩, ⟨36, true, (181659/1000000)⟩, ⟨123, true, (337673/1000000)⟩, ⟨235, true, (350363/1000000)⟩, ⟨35, true, (374871/500000)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨249, false, (781429919839/1000000000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 33, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 54, 60, 61, 67, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [47, 64, 36, 66, 42, 41, 80], ⟨237, true, (164701/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 65, 37, 67, 18, 72, 9], ⟨367, true, (4687/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [48, 5, 38, 34, 45, 42, 37], ⟨37, true, (262803/1000000)⟩⟩, ⟨.polynomial 57, [84, 1], ⟨35, true, (374917/500000)⟩⟩, ⟨.polynomial 58, [85, 7], ⟨58, true, (178003/250000)⟩⟩, ⟨.polynomial 59, [86, 8], ⟨89, true, (178003/250000)⟩⟩, ⟨.polynomial 60, [73, 7], ⟨124, true, (358397/500000)⟩⟩, ⟨.polynomial 104, [21, 91, 41], ⟨25, true, (8443/25000)⟩⟩]
def state72 : List Endpoint := [⟨25, true, (8443/25000)⟩, ⟨124, true, (358397/500000)⟩, ⟨89, true, (178003/250000)⟩, ⟨58, true, (178003/250000)⟩, ⟨35, true, (374917/500000)⟩, ⟨37, true, (262803/1000000)⟩, ⟨367, true, (4687/31250)⟩, ⟨237, true, (164701/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 62, [68, 5, 80], ⟨57, false, (129487/250000)⟩⟩, ⟨.polynomial 1, [95, 93, 16], ⟨45, true, (213959/500000)⟩⟩, ⟨.polynomial 63, [95, 43, 10], ⟨48, true, (12689/31250)⟩⟩, ⟨.polynomial 65, [92, 22, 26], ⟨79, true, (45061/125000)⟩⟩, ⟨.polynomial 66, [11, 89, 84], ⟨235, true, (350701/1000000)⟩⟩, ⟨.polynomial 67, [26, 89, 84], ⟨123, true, (42249/125000)⟩⟩, ⟨.polynomial 68, [93, 91, 20], ⟨245, true, (3931/12500)⟩⟩, ⟨.polynomial 69, [91, 90, 25], ⟨129, true, (77923/250000)⟩⟩]
def state73 : List Endpoint := [⟨129, true, (77923/250000)⟩, ⟨245, true, (3931/12500)⟩, ⟨123, true, (42249/125000)⟩, ⟨235, true, (350701/1000000)⟩, ⟨79, true, (45061/125000)⟩, ⟨48, true, (12689/31250)⟩, ⟨45, true, (213959/500000)⟩, ⟨57, false, (129487/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 72, [83, 16, 19], ⟨468, true, (335843/1000000)⟩⟩, ⟨.polynomial 73, [81, 26, 80], ⟨189, true, (401507/1000000)⟩⟩, ⟨.polynomial 2, [105, 13, 10, 53, 78], ⟨28, true, (131993/1000000)⟩⟩, ⟨.polynomial 97, [46, 103, 11, 105, 75], ⟨26, true, (94719/1000000)⟩⟩, ⟨.polynomial 74, [16, 101, 17, 104, 11], ⟨36, true, (181823/1000000)⟩⟩, ⟨.polynomial 92, [105, 54, 16, 102, 12], ⟨68, true, (160589/1000000)⟩⟩, ⟨.polynomial 75, [106, 16, 61, 0, 77], ⟨69, true, (101603/1000000)⟩⟩, ⟨.polynomial 76, [9, 52, 103, 16, 73], ⟨234, true, (176809/1000000)⟩⟩]
def state74 : List Endpoint := [⟨234, true, (176809/1000000)⟩, ⟨69, true, (101603/1000000)⟩, ⟨68, true, (160589/1000000)⟩, ⟨36, true, (181823/1000000)⟩, ⟨26, true, (94719/1000000)⟩, ⟨28, true, (131993/1000000)⟩, ⟨189, true, (401507/1000000)⟩, ⟨468, true, (335843/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 77, [10, 47, 104, 8, 74], ⟨239, true, (64939/250000)⟩⟩, ⟨.polynomial 7, [21, 98, 60, 45, 86], ⟨358, true, (111221/1000000)⟩⟩, ⟨.polynomial 106, [11, 63, 19, 94, 77], ⟨145, true, (139327/1000000)⟩⟩, ⟨.polynomial 107, [20, 94, 106, 65, 32], ⟨147, true, (35481/200000)⟩⟩, ⟨.polynomial 10, [24, 93, 59, 49, 46], ⟨59, true, (71039/500000)⟩⟩, ⟨.polynomial 14, [22, 100, 105, 103, 81], ⟨146, true, (237027/1000000)⟩⟩, ⟨.polynomial 78, [54, 75, 63, 102, 88], ⟨578, true, (70323/500000)⟩⟩, ⟨.polynomial 18, [55, 101, 19, 103, 89], ⟨579, true, (159541/1000000)⟩⟩]
def state75 : List Endpoint := [⟨579, true, (159541/1000000)⟩, ⟨578, true, (70323/500000)⟩, ⟨146, true, (237027/1000000)⟩, ⟨59, true, (71039/500000)⟩, ⟨147, true, (35481/200000)⟩, ⟨145, true, (139327/1000000)⟩, ⟨358, true, (111221/1000000)⟩, ⟨239, true, (64939/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 21, [13, 76, 26, 112, 81], ⟨38, true, (145517/1000000)⟩⟩, ⟨.polynomial 99, [37, 120, 108, 29, 63, 12, 90], ⟨256, true, (75151/500000)⟩⟩, ⟨.polynomial 80, [115, 8, 37, 30, 12, 106, 60], ⟨78, true, (91289/500000)⟩⟩, ⟨.polynomial 100, [62, 63, 114, 60, 120, 21, 54], ⟨27, true, (162493/1000000)⟩⟩, ⟨.polynomial 31, [120, 64, 117, 58, 60, 107, 95], ⟨567, true, (81379/500000)⟩⟩, ⟨.polynomial 105, [102, 16, 119, 54, 8, 108, 49], ⟨15, true, (152393/1000000)⟩⟩, ⟨.polynomial 81, [28, 83, 107, 35, 27, 110, 93], ⟨347, true, (128771/1000000)⟩⟩, ⟨.polynomial 108, [15, 103, 112, 41, 119, 11, 55], ⟨248, true, (173919/1000000)⟩⟩]
def state76 : List Endpoint := [⟨248, true, (173919/1000000)⟩, ⟨347, true, (128771/1000000)⟩, ⟨15, true, (152393/1000000)⟩, ⟨567, true, (81379/500000)⟩, ⟨27, true, (162493/1000000)⟩, ⟨78, true, (91289/500000)⟩, ⟨256, true, (75151/500000)⟩, ⟨38, true, (145517/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨248, true, (173919/1000000)⟩, ⟨347, true, (128771/1000000)⟩, ⟨15, true, (152393/1000000)⟩, ⟨567, true, (81379/500000)⟩, ⟨27, true, (162493/1000000)⟩, ⟨78, true, (91289/500000)⟩, ⟨256, true, (75151/500000)⟩, ⟨38, true, (145517/1000000)⟩, ⟨579, true, (159541/1000000)⟩, ⟨578, true, (70323/500000)⟩, ⟨146, true, (237027/1000000)⟩, ⟨59, true, (71039/500000)⟩, ⟨145, true, (139327/1000000)⟩, ⟨239, true, (64939/250000)⟩, ⟨234, true, (176809/1000000)⟩, ⟨69, true, (101603/1000000)⟩, ⟨36, true, (181823/1000000)⟩, ⟨26, true, (94719/1000000)⟩, ⟨189, true, (401507/1000000)⟩, ⟨468, true, (335843/1000000)⟩, ⟨129, true, (77923/250000)⟩, ⟨245, true, (3931/12500)⟩, ⟨123, true, (42249/125000)⟩, ⟨235, true, (350701/1000000)⟩, ⟨79, true, (45061/125000)⟩, ⟨48, true, (12689/31250)⟩, ⟨45, true, (213959/500000)⟩, ⟨57, false, (129487/250000)⟩, ⟨124, true, (358397/500000)⟩, ⟨89, true, (178003/250000)⟩, ⟨58, true, (178003/250000)⟩, ⟨35, true, (374917/500000)⟩, ⟨367, true, (4687/31250)⟩, ⟨237, true, (164701/1000000)⟩, ⟨478, true, (130681/1000000)⟩, ⟨127, true, (11513/31250)⟩, ⟨678, true, (56081/500000)⟩, ⟨456, true, (120959/500000)⟩, ⟨179, true, (215507/1000000)⟩, ⟨679, true, (82953/500000)⟩, ⟨135, false, (860181/1000000)⟩, ⟨134, false, (3443/4000)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (87291994771/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 42, 43, 47, 49, 55, 58, 59, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 82, [76, 38, 42, 35, 13, 60, 47], ⟨137, true, (26721/125000)⟩⟩, ⟨.polynomial 36, [15, 61, 29, 44, 23, 35, 42], ⟨278, true, (42197/250000)⟩⟩, ⟨.polynomial 38, [28, 61, 67, 26, 27, 10, 54], ⟨479, true, (6309/40000)⟩⟩, ⟨.polynomial 109, [26, 41, 77, 69, 25, 11, 43], ⟨279, true, (9887/50000)⟩⟩, ⟨.polynomial 101, [8, 85, 79], ⟨24, true, (348493/1000000)⟩⟩, ⟨.polynomial 102, [22, 85, 11], ⟨25, true, (338021/1000000)⟩⟩, ⟨.polynomial 94, [62, 22, 86], ⟨356, false, (37433/62500)⟩⟩, ⟨.polynomial 42, [87, 84, 10], ⟨57, true, (174379/500000)⟩⟩]
def state77 : List Endpoint := [⟨57, true, (174379/500000)⟩, ⟨356, false, (37433/62500)⟩, ⟨25, true, (338021/1000000)⟩, ⟨24, true, (348493/1000000)⟩, ⟨279, true, (9887/50000)⟩, ⟨479, true, (6309/40000)⟩, ⟨278, true, (42197/250000)⟩, ⟨137, true, (26721/125000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 44, [85, 23, 47], ⟨79, true, (360509/1000000)⟩⟩, ⟨.polynomial 103, [14, 60, 68], ⟨79, false, (150003/250000)⟩⟩, ⟨.polynomial 95, [8, 6, 69], ⟨289, true, (57441/125000)⟩⟩, ⟨.polynomial 87, [79, 10, 73], ⟨135, true, (56487/100000)⟩⟩, ⟨.polynomial 50, [80, 78, 20], ⟨359, true, (345541/1000000)⟩⟩, ⟨.polynomial 88, [16, 22, 49], ⟨568, true, (207783/500000)⟩⟩, ⟨.polynomial 89, [35, 64], ⟨345, true, (69947/500000)⟩⟩, ⟨.polynomial 110, [27], ⟨134, false, (860673/1000000)⟩⟩]
def state78 : List Endpoint := [⟨134, false, (860673/1000000)⟩, ⟨345, true, (69947/500000)⟩, ⟨568, true, (207783/500000)⟩, ⟨359, true, (345541/1000000)⟩, ⟨135, true, (56487/100000)⟩, ⟨289, true, (57441/125000)⟩, ⟨79, false, (150003/250000)⟩, ⟨79, true, (360509/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 90, [1], ⟨135, false, (430053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 88, 32, 34, 48, 40, 4], ⟨356, true, (210383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 85, 97, 34, 9, 84, 56], ⟨679, true, (8313/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 86, 98, 35, 48, 61, 37], ⟨689, true, (390571/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [73, 57, 100, 102, 15, 14], ⟨26, true, (47423/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [48, 24, 98, 101, 51, 26], ⟨68, true, (160627/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [49, 25, 99, 102, 105, 45, 55], ⟨236, true, (30429/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [75, 9, 1, 103, 34, 52], ⟨69, true, (101689/1000000)⟩⟩]
def state79 : List Endpoint := [⟨69, true, (101689/1000000)⟩, ⟨236, true, (30429/200000)⟩, ⟨68, true, (160627/1000000)⟩, ⟨26, true, (47423/500000)⟩, ⟨689, true, (390571/1000000)⟩, ⟨679, true, (8313/50000)⟩, ⟨356, true, (210383/500000)⟩, ⟨135, false, (430053/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [76, 10, 2, 104, 102, 85, 42], ⟨169, true, (125767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [77, 34, 30, 17, 103, 86, 43], ⟨179, true, (107941/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [16, 7, 2, 103, 33, 69, 68], ⟨368, true, (30909/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 7, 3, 5, 53, 92, 91], ⟨456, true, (48479/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [79, 87, 19, 33, 54, 93, 92], ⟨457, true, (128573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 96, 101, 6, 27, 72, 89], ⟨678, true, (112191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [76, 27, 96, 31, 52, 58, 50], ⟨127, true, (368599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [77, 28, 97, 32, 98, 41, 6], ⟨167, true, (58483/500000)⟩⟩]
def state80 : List Endpoint := [⟨167, true, (58483/500000)⟩, ⟨127, true, (368599/1000000)⟩, ⟨678, true, (112191/1000000)⟩, ⟨457, true, (128573/1000000)⟩, ⟨456, true, (48479/200000)⟩, ⟨368, true, (30909/200000)⟩, ⟨179, true, (107941/500000)⟩, ⟨169, true, (125767/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨167, true, (58483/500000)⟩, ⟨127, true, (368599/1000000)⟩, ⟨678, true, (112191/1000000)⟩, ⟨457, true, (128573/1000000)⟩, ⟨456, true, (48479/200000)⟩, ⟨368, true, (30909/200000)⟩, ⟨179, true, (107941/500000)⟩, ⟨169, true, (125767/1000000)⟩, ⟨69, true, (101689/1000000)⟩, ⟨236, true, (30429/200000)⟩, ⟨26, true, (47423/500000)⟩, ⟨679, true, (8313/50000)⟩, ⟨356, true, (210383/500000)⟩, ⟨135, false, (430053/500000)⟩, ⟨134, false, (860673/1000000)⟩, ⟨345, true, (69947/500000)⟩, ⟨359, true, (345541/1000000)⟩, ⟨135, true, (56487/100000)⟩, ⟨289, true, (57441/125000)⟩, ⟨57, true, (174379/500000)⟩, ⟨356, false, (37433/62500)⟩, ⟨24, true, (348493/1000000)⟩, ⟨137, true, (26721/125000)⟩, ⟨248, true, (173919/1000000)⟩, ⟨15, true, (152393/1000000)⟩, ⟨567, true, (81379/500000)⟩, ⟨78, true, (91289/500000)⟩, ⟨256, true, (75151/500000)⟩, ⟨38, true, (145517/1000000)⟩, ⟨578, true, (70323/500000)⟩, ⟨59, true, (71039/500000)⟩, ⟨36, true, (181823/1000000)⟩, ⟨468, true, (335843/1000000)⟩, ⟨123, true, (42249/125000)⟩, ⟨235, true, (350701/1000000)⟩, ⟨35, true, (374917/500000)⟩, ⟨367, true, (4687/31250)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨128, false, (354284289373/500000000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 27, 31, 32, 34, 35, 37, 38, 39, 41, 43, 48, 51, 54, 55, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [20, 25, 36, 63, 64, 60, 32], ⟨478, true, (32677/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [41, 56, 30, 58, 35, 34, 71], ⟨237, true, (82431/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 57, 31, 59, 14, 64, 7], ⟨367, true, (150033/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [42, 5, 32, 28, 38, 34, 31], ⟨37, true, (262953/1000000)⟩⟩, ⟨.polynomial 57, [75, 1], ⟨35, true, (749883/1000000)⟩⟩, ⟨.polynomial 58, [76, 7], ⟨58, true, (712041/1000000)⟩⟩, ⟨.polynomial 59, [77, 8], ⟨89, true, (712041/1000000)⟩⟩, ⟨.polynomial 60, [65, 7], ⟨124, true, (44801/62500)⟩⟩]
def state81 : List Endpoint := [⟨124, true, (44801/62500)⟩, ⟨89, true, (712041/1000000)⟩, ⟨58, true, (712041/1000000)⟩, ⟨35, true, (749883/1000000)⟩, ⟨37, true, (262953/1000000)⟩, ⟨367, true, (150033/1000000)⟩, ⟨237, true, (82431/500000)⟩, ⟨478, true, (32677/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 104, [18, 82, 35], ⟨25, true, (84537/250000)⟩⟩, ⟨.polynomial 62, [60, 5, 72], ⟨57, false, (258899/500000)⟩⟩, ⟨.polynomial 1, [86, 84, 14], ⟨45, true, (85679/200000)⟩⟩, ⟨.polynomial 63, [86, 37, 10], ⟨48, true, (203143/500000)⟩⟩, ⟨.polynomial 65, [83, 20, 23], ⟨79, true, (360949/1000000)⟩⟩, ⟨.polynomial 66, [11, 81, 76], ⟨235, true, (175431/500000)⟩⟩, ⟨.polynomial 67, [23, 81, 76], ⟨123, true, (67629/200000)⟩⟩, ⟨.polynomial 68, [84, 83, 18], ⟨245, true, (314573/1000000)⟩⟩]
def state82 : List Endpoint := [⟨245, true, (314573/1000000)⟩, ⟨123, true, (67629/200000)⟩, ⟨235, true, (175431/500000)⟩, ⟨79, true, (360949/1000000)⟩, ⟨48, true, (203143/500000)⟩, ⟨45, true, (85679/200000)⟩, ⟨57, false, (258899/500000)⟩, ⟨25, true, (84537/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 69, [83, 82, 23], ⟨129, true, (311767/1000000)⟩⟩, ⟨.polynomial 72, [75, 16, 19], ⟨468, true, (335899/1000000)⟩⟩, ⟨.polynomial 73, [73, 24, 72], ⟨189, true, (200941/500000)⟩⟩, ⟨.polynomial 2, [96, 13, 10, 47, 70], ⟨28, true, (16513/125000)⟩⟩, ⟨.polynomial 97, [41, 94, 11, 96, 68], ⟨26, true, (5929/62500)⟩⟩, ⟨.polynomial 74, [16, 92, 17, 95, 11], ⟨36, true, (22739/125000)⟩⟩, ⟨.polynomial 92, [96, 48, 16, 93, 12], ⟨68, true, (160679/1000000)⟩⟩, ⟨.polynomial 75, [97, 16, 53, 0, 70], ⟨69, true, (101701/1000000)⟩⟩]
def state83 : List Endpoint := [⟨69, true, (101701/1000000)⟩, ⟨68, true, (160679/1000000)⟩, ⟨36, true, (22739/125000)⟩, ⟨26, true, (5929/62500)⟩, ⟨28, true, (16513/125000)⟩, ⟨189, true, (200941/500000)⟩, ⟨468, true, (335899/1000000)⟩, ⟨129, true, (311767/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 76, [9, 47, 94, 16, 67], ⟨234, true, (4427/25000)⟩⟩, ⟨.polynomial 77, [10, 43, 95, 8, 68], ⟨239, true, (32527/125000)⟩⟩, ⟨.polynomial 7, [21, 90, 54, 41, 78], ⟨358, true, (13907/125000)⟩⟩, ⟨.polynomial 10, [22, 83, 51, 43, 40], ⟨59, true, (4447/31250)⟩⟩, ⟨.polynomial 14, [20, 90, 95, 93, 72], ⟨146, true, (237031/1000000)⟩⟩, ⟨.polynomial 78, [48, 67, 55, 92, 78], ⟨578, true, (140769/1000000)⟩⟩, ⟨.polynomial 18, [49, 91, 17, 93, 79], ⟨579, true, (31941/200000)⟩⟩, ⟨.polynomial 21, [11, 68, 24, 101, 73], ⟨38, true, (145567/1000000)⟩⟩]
def state84 : List Endpoint := [⟨38, true, (145567/1000000)⟩, ⟨579, true, (31941/200000)⟩, ⟨578, true, (140769/1000000)⟩, ⟨146, true, (237031/1000000)⟩, ⟨59, true, (4447/31250)⟩, ⟨358, true, (13907/125000)⟩, ⟨239, true, (32527/125000)⟩, ⟨234, true, (4427/25000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨38, true, (145567/1000000)⟩, ⟨579, true, (31941/200000)⟩, ⟨578, true, (140769/1000000)⟩, ⟨146, true, (237031/1000000)⟩, ⟨59, true, (4447/31250)⟩, ⟨358, true, (13907/125000)⟩, ⟨239, true, (32527/125000)⟩, ⟨234, true, (4427/25000)⟩, ⟨69, true, (101701/1000000)⟩, ⟨68, true, (160679/1000000)⟩, ⟨36, true, (22739/125000)⟩, ⟨26, true, (5929/62500)⟩, ⟨189, true, (200941/500000)⟩, ⟨468, true, (335899/1000000)⟩, ⟨245, true, (314573/1000000)⟩, ⟨123, true, (67629/200000)⟩, ⟨235, true, (175431/500000)⟩, ⟨79, true, (360949/1000000)⟩, ⟨48, true, (203143/500000)⟩, ⟨45, true, (85679/200000)⟩, ⟨57, false, (258899/500000)⟩, ⟨124, true, (44801/62500)⟩, ⟨89, true, (712041/1000000)⟩, ⟨58, true, (712041/1000000)⟩, ⟨35, true, (749883/1000000)⟩, ⟨37, true, (262953/1000000)⟩, ⟨367, true, (150033/1000000)⟩, ⟨237, true, (82431/500000)⟩, ⟨478, true, (32677/250000)⟩, ⟨127, true, (368599/1000000)⟩, ⟨678, true, (112191/1000000)⟩, ⟨179, true, (107941/500000)⟩, ⟨679, true, (8313/50000)⟩, ⟨134, false, (860673/1000000)⟩, ⟨135, true, (56487/100000)⟩, ⟨57, true, (174379/500000)⟩, ⟨356, false, (37433/62500)⟩, ⟨137, true, (26721/125000)⟩, ⟨389, true, (152063/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (182726354929/250000000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨235, false, (22717/40000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (50678972627/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 38, 43, 46, 49, 51, 52, 54, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 80, [70, 5, 30, 24, 9, 62, 36], ⟨78, true, (182693/1000000)⟩⟩, ⟨.polynomial 31, [74, 38, 71, 35, 36, 62, 50], ⟨567, true, (81449/500000)⟩⟩, ⟨.polynomial 81, [21, 41, 61, 27, 20, 64, 49], ⟨347, true, (128877/1000000)⟩⟩, ⟨.polynomial 82, [72, 34, 41, 32, 9, 57, 46], ⟨137, true, (4279/20000)⟩⟩, ⟨.polynomial 36, [11, 58, 25, 43, 19, 32, 37], ⟨278, true, (168869/1000000)⟩⟩, ⟨.polynomial 38, [24, 58, 64, 22, 23, 6, 52], ⟨479, true, (19743/125000)⟩⟩, ⟨.polynomial 94, [56, 16, 79], ⟨356, false, (598839/1000000)⟩⟩, ⟨.polynomial 42, [80, 77, 5], ⟨57, true, (174449/500000)⟩⟩]
def state85 : List Endpoint := [⟨57, true, (174449/500000)⟩, ⟨356, false, (598839/1000000)⟩, ⟨479, true, (19743/125000)⟩, ⟨278, true, (168869/1000000)⟩, ⟨137, true, (4279/20000)⟩, ⟨347, true, (128877/1000000)⟩, ⟨567, true, (81449/500000)⟩, ⟨78, true, (182693/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 44, [78, 16, 40], ⟨79, true, (360961/1000000)⟩⟩, ⟨.polynomial 103, [8, 55, 62], ⟨79, false, (599897/1000000)⟩⟩, ⟨.polynomial 87, [72, 6, 66], ⟨135, true, (141263/250000)⟩⟩, ⟨.polynomial 50, [73, 71, 12], ⟨359, true, (69141/200000)⟩⟩, ⟨.polynomial 88, [10, 14, 42], ⟨568, true, (207929/500000)⟩⟩, ⟨.polynomial 89, [27, 58], ⟨345, true, (27987/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 79, 22, 25, 38, 30, 2], ⟨356, true, (420909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 76, 87, 25, 6, 75, 46], ⟨679, true, (10403/62500)⟩⟩]
def state86 : List Endpoint := [⟨679, true, (10403/62500)⟩, ⟨356, true, (420909/1000000)⟩, ⟨345, true, (27987/200000)⟩, ⟨568, true, (207929/500000)⟩, ⟨359, true, (69141/200000)⟩, ⟨135, true, (141263/250000)⟩, ⟨79, false, (599897/1000000)⟩, ⟨79, true, (360961/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 77, 88, 26, 38, 54, 28], ⟨689, true, (78139/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [37, 15, 87, 90, 40, 16], ⟨68, true, (1607/10000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 16, 88, 91, 94, 34, 45], ⟨236, true, (7611/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 6, 1, 92, 23, 41], ⟨69, true, (50873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 7, 2, 93, 91, 75, 32], ⟨169, true, (125807/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [11, 5, 1, 91, 21, 60, 59], ⟨368, true, (77287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 5, 2, 4, 41, 81, 80], ⟨456, true, (48531/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 84, 89, 4, 18, 62, 77], ⟨678, true, (112207/1000000)⟩⟩]
def state87 : List Endpoint := [⟨678, true, (112207/1000000)⟩, ⟨456, true, (48531/200000)⟩, ⟨368, true, (77287/500000)⟩, ⟨169, true, (125807/1000000)⟩, ⟨69, true, (50873/500000)⟩, ⟨236, true, (7611/50000)⟩, ⟨68, true, (1607/10000)⟩, ⟨689, true, (78139/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨678, true, (112207/1000000)⟩, ⟨456, true, (48531/200000)⟩, ⟨368, true, (77287/500000)⟩, ⟨169, true, (125807/1000000)⟩, ⟨69, true, (50873/500000)⟩, ⟨236, true, (7611/50000)⟩, ⟨679, true, (10403/62500)⟩, ⟨356, true, (420909/1000000)⟩, ⟨345, true, (27987/200000)⟩, ⟨135, true, (141263/250000)⟩, ⟨57, true, (174449/500000)⟩, ⟨356, false, (598839/1000000)⟩, ⟨479, true, (19743/125000)⟩, ⟨137, true, (4279/20000)⟩, ⟨347, true, (128877/1000000)⟩, ⟨567, true, (81449/500000)⟩, ⟨78, true, (182693/1000000)⟩, ⟨38, true, (145567/1000000)⟩, ⟨578, true, (140769/1000000)⟩, ⟨146, true, (237031/1000000)⟩, ⟨36, true, (22739/125000)⟩, ⟨468, true, (335899/1000000)⟩, ⟨123, true, (67629/200000)⟩, ⟨235, true, (175431/500000)⟩, ⟨35, true, (749883/1000000)⟩, ⟨367, true, (150033/1000000)⟩, ⟨378, true, (59063/500000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨123, false, (19560404699/40000000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 34, 37, 39, 40, 48, 50, 63, 64, 65, 66, 68, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 12, 42, 14, 43, 19, 3], ⟨167, true, (116979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 16, 26, 45, 46, 42, 22], ⟨478, true, (65361/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 39, 20, 41, 25, 24, 53], ⟨237, true, (10309/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 40, 21, 42, 10, 46, 5], ⟨367, true, (75029/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [31, 4, 22, 19, 28, 24, 21], ⟨37, true, (52607/200000)⟩⟩, ⟨.polynomial 57, [57, 1], ⟨35, true, (187477/250000)⟩⟩, ⟨.polynomial 58, [58, 6], ⟨58, true, (712057/1000000)⟩⟩, ⟨.polynomial 59, [59, 7], ⟨89, true, (712057/1000000)⟩⟩]
def state88 : List Endpoint := [⟨89, true, (712057/1000000)⟩, ⟨58, true, (712057/1000000)⟩, ⟨35, true, (187477/250000)⟩, ⟨37, true, (52607/200000)⟩, ⟨367, true, (75029/500000)⟩, ⟨237, true, (10309/62500)⟩, ⟨478, true, (65361/500000)⟩, ⟨167, true, (116979/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 60, [48, 7], ⟨124, true, (716829/1000000)⟩⟩, ⟨.polynomial 62, [43, 4, 53], ⟨57, false, (129429/250000)⟩⟩, ⟨.polynomial 1, [66, 64, 11], ⟨45, true, (85731/200000)⟩⟩, ⟨.polynomial 63, [66, 27, 9], ⟨48, true, (81283/200000)⟩⟩, ⟨.polynomial 65, [64, 16, 18], ⟨79, true, (180597/500000)⟩⟩, ⟨.polynomial 66, [10, 62, 57], ⟨235, true, (10967/31250)⟩⟩, ⟨.polynomial 67, [19, 62, 57], ⟨123, true, (16911/50000)⟩⟩, ⟨.polynomial 69, [63, 62, 18], ⟨129, true, (311807/1000000)⟩⟩]
def state89 : List Endpoint := [⟨129, true, (311807/1000000)⟩, ⟨123, true, (16911/50000)⟩, ⟨235, true, (10967/31250)⟩, ⟨79, true, (180597/500000)⟩, ⟨48, true, (81283/200000)⟩, ⟨45, true, (85731/200000)⟩, ⟨57, false, (129429/250000)⟩, ⟨124, true, (716829/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 72, [56, 14, 16], ⟨468, true, (335929/1000000)⟩⟩, ⟨.polynomial 74, [11, 69, 12, 71, 7], ⟨36, true, (4549/25000)⟩⟩, ⟨.polynomial 92, [72, 34, 11, 70, 8], ⟨68, true, (20091/125000)⟩⟩, ⟨.polynomial 7, [13, 64, 36, 27, 54], ⟨358, true, (4451/40000)⟩⟩, ⟨.polynomial 14, [11, 63, 68, 66, 50], ⟨146, true, (237033/1000000)⟩⟩, ⟨.polynomial 18, [31, 63, 8, 65, 53], ⟨579, true, (159791/1000000)⟩⟩, ⟨.polynomial 80, [74, 2, 22, 16, 3, 66, 33], ⟨78, true, (36551/200000)⟩⟩, ⟨.polynomial 31, [77, 36, 75, 32, 33, 66, 56], ⟨567, true, (162971/1000000)⟩⟩]
def state90 : List Endpoint := [⟨567, true, (162971/1000000)⟩, ⟨78, true, (36551/200000)⟩, ⟨579, true, (159791/1000000)⟩, ⟨146, true, (237033/1000000)⟩, ⟨358, true, (4451/40000)⟩, ⟨68, true, (20091/125000)⟩, ⟨36, true, (4549/25000)⟩, ⟨468, true, (335929/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨567, true, (162971/1000000)⟩, ⟨78, true, (36551/200000)⟩, ⟨579, true, (159791/1000000)⟩, ⟨146, true, (237033/1000000)⟩, ⟨36, true, (4549/25000)⟩, ⟨468, true, (335929/1000000)⟩, ⟨129, true, (311807/1000000)⟩, ⟨123, true, (16911/50000)⟩, ⟨235, true, (10967/31250)⟩, ⟨79, true, (180597/500000)⟩, ⟨48, true, (81283/200000)⟩, ⟨45, true, (85731/200000)⟩, ⟨57, false, (129429/250000)⟩, ⟨124, true, (716829/1000000)⟩, ⟨89, true, (712057/1000000)⟩, ⟨58, true, (712057/1000000)⟩, ⟨35, true, (187477/250000)⟩, ⟨37, true, (52607/200000)⟩, ⟨478, true, (65361/500000)⟩, ⟨378, true, (59063/500000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 50, 53, 55, 60, 61, 62, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 81, [11, 19, 25, 17, 10, 28, 21], ⟨347, true, (64467/500000)⟩⟩, ⟨.polynomial 38, [12, 23, 26, 10, 11, 3, 22], ⟨479, true, (158061/1000000)⟩⟩, ⟨.polynomial 86, [6, 37, 29], ⟨13, true, (9199/25000)⟩⟩, ⟨.polynomial 40, [41, 38, 6], ⟨14, true, (423033/1000000)⟩⟩, ⟨.polynomial 41, [41, 5, 22], ⟨48, true, (406477/1000000)⟩⟩, ⟨.polynomial 50, [33, 31, 7], ⟨359, true, (345791/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [18, 6, 40, 42, 21, 7], ⟨68, true, (160739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [27, 5, 33, 6, 14, 20, 13], ⟨127, true, (18437/50000)⟩⟩]
def state91 : List Endpoint := [⟨127, true, (18437/50000)⟩, ⟨68, true, (160739/1000000)⟩, ⟨359, true, (345791/1000000)⟩, ⟨48, true, (406477/1000000)⟩, ⟨14, true, (423033/1000000)⟩, ⟨13, true, (9199/25000)⟩, ⟨479, true, (158061/1000000)⟩, ⟨347, true, (64467/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-187477/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-9199/25000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-406477/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-712057/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[0]), ((-423033/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-10967/31250),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-16911/50000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-311807/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-345791/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-335929/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-160739/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-36551/200000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-18437/50000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (187477/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((187477/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (9199/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((9199/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (406477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((406477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (712057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((712057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (423033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((423033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (10967/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((10967/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (16911/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((16911/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (311807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((311807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (345791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((345791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (335929/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((335929/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (160739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((160739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (36551/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((36551/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (18437/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((18437/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((166217/1000000),(42009/100000)), ((152913/500000),(470639/1000000)), ((175143/250000),(216321/250000)), ((572577/1000000),(107067/125000)), ((572577/1000000),(216321/250000)), ((156597/250000),(107067/125000)), ((83721/500000),(254/625)), ((328227/1000000),(73437/125000)), ((56271/100000),(94719/125000)), ((348957/1000000),(972471/2000000)), ((867197/1000000),1), ((166217/1000000),(42909/125000)), ((217041/1000000),(259797/500000)), ((175641/200000),1)]

def box0 : Box := [((81877/500000),(219007/500000)), ((152913/500000),(485403/1000000)), ((16161/25000),(873751/1000000)), ((530887/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(861047/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((206611/250000),1), ((81877/500000),(90617/250000)), ((204489/1000000),(133097/250000)), ((53429/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(81877/500000)⟩, ⟨1,2,true,(16161/25000)⟩, ⟨2,0,false,(439921/1000000)⟩, ⟨3,3,true,(530887/1000000)⟩, ⟨4,10,true,(206611/250000)⟩, ⟨4,13,true,(53429/62500)⟩, ⟨5,0,false,(219007/500000)⟩, ⟨6,11,true,(81877/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((81877/500000),(219007/500000)), ((152913/500000),(480951/1000000)), ((349313/500000),(216657/250000)), ((530887/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(860251/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((863949/1000000),1), ((81877/500000),(90617/250000)), ((208273/1000000),(13199/25000)), ((53429/62500),1)]
def cutGroup1 : List Cut := [⟨7,2,true,(65677/100000)⟩, ⟨8,1,false,(480951/1000000)⟩, ⟨8,2,true,(349313/500000)⟩, ⟨9,12,true,(208273/1000000)⟩, ⟨10,2,false,(216657/250000)⟩, ⟨10,10,true,(863949/1000000)⟩, ⟨11,12,false,(13199/25000)⟩, ⟨12,5,false,(860251/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((81877/500000),(219007/500000)), ((152913/500000),(480951/1000000)), ((349313/500000),(216657/250000)), ((272933/500000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(860251/1000000)), ((155247/1000000),(104151/250000)), ((324493/1000000),(609513/1000000)), ((132127/250000),(12077/15625)), ((346509/1000000),(972471/2000000)), ((863949/1000000),1), ((81877/500000),(90617/250000)), ((208273/1000000),(13199/25000)), ((53429/62500),1)]
def cutGroup2 : List Cut := [⟨13,3,true,(272933/500000)⟩, ⟨14,7,false,(609513/1000000)⟩, ⟨15,7,true,(324493/1000000)⟩, ⟨16,9,true,(346509/1000000)⟩, ⟨17,8,false,(12077/15625)⟩, ⟨18,6,true,(155247/1000000)⟩, ⟨19,6,false,(104151/250000)⟩, ⟨20,8,true,(132127/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((165833/1000000),(219007/500000)), ((152913/500000),(480951/1000000)), ((349313/500000),(34643/40000)), ((272933/500000),(860251/1000000)), ((516421/1000000),(34643/40000)), ((620309/1000000),(860251/1000000)), ((155247/1000000),(104151/250000)), ((324493/1000000),(609513/1000000)), ((561607/1000000),(12077/15625)), ((346509/1000000),(972471/2000000)), ((863949/1000000),1), ((165833/1000000),(175063/500000)), ((208273/1000000),(13199/25000)), ((53429/62500),1)]
def cutGroup3 : List Cut := [⟨21,11,false,(175063/500000)⟩, ⟨22,8,true,(561607/1000000)⟩, ⟨23,3,false,(860251/1000000)⟩, ⟨24,4,false,(216657/250000)⟩, ⟨25,0,true,(165833/1000000)⟩, ⟨26,11,true,(165833/1000000)⟩, ⟨27,2,false,(34643/40000)⟩, ⟨28,4,false,(34643/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((165997/1000000),(424519/1000000)), ((152913/500000),(480951/1000000)), ((349313/500000),(34643/40000)), ((57231/100000),(858621/1000000)), ((272933/500000),(34643/40000)), ((78227/125000),(858621/1000000)), ((155247/1000000),(104151/250000)), ((324493/1000000),(609513/1000000)), ((561607/1000000),(12077/15625)), ((346509/1000000),(972471/2000000)), ((863949/1000000),1), ((165833/1000000),(175063/500000)), ((208273/1000000),(13199/25000)), ((53429/62500),1)]
def cutGroup4 : List Cut := [⟨29,3,false,(858621/1000000)⟩, ⟨30,5,false,(858621/1000000)⟩, ⟨31,5,true,(78227/125000)⟩, ⟨32,4,true,(272933/500000)⟩, ⟨0,0,true,(165997/1000000)⟩, ⟨2,0,false,(216881/500000)⟩, ⟨3,3,true,(57231/100000)⟩, ⟨4,0,false,(424519/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((165997/1000000),(424519/1000000)), ((152913/500000),(94433/200000)), ((87467/125000),(865729/1000000)), ((57231/100000),(858621/1000000)), ((272933/500000),(34643/40000)), ((78227/125000),(858621/1000000)), ((155247/1000000),(104151/250000)), ((324493/1000000),(609513/1000000)), ((561607/1000000),(12077/15625)), ((346509/1000000),(972471/2000000)), ((866099/1000000),1), ((165997/1000000),(175063/500000)), ((107963/500000),(130071/250000)), ((877967/1000000),1)]
def cutGroup5 : List Cut := [⟨4,13,true,(877967/1000000)⟩, ⟨6,11,true,(165997/1000000)⟩, ⟨8,1,false,(94433/200000)⟩, ⟨8,2,true,(87467/125000)⟩, ⟨9,12,true,(107963/500000)⟩, ⟨10,2,false,(865729/1000000)⟩, ⟨10,10,true,(866099/1000000)⟩, ⟨11,12,false,(130071/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((165997/1000000),(424519/1000000)), ((152913/500000),(94433/200000)), ((87467/125000),(865729/1000000)), ((57231/100000),(858621/1000000)), ((272933/500000),(34643/40000)), ((78227/125000),(214239/250000)), ((32649/200000),(203919/500000)), ((20421/62500),(595859/1000000)), ((561607/1000000),(189529/250000)), ((21797/62500),(972471/2000000)), ((866099/1000000),1), ((165997/1000000),(171841/500000)), ((107963/500000),(130071/250000)), ((877967/1000000),1)]
def cutGroup6 : List Cut := [⟨12,5,false,(214239/250000)⟩, ⟨14,7,false,(595859/1000000)⟩, ⟨15,7,true,(20421/62500)⟩, ⟨16,9,true,(21797/62500)⟩, ⟨17,8,false,(189529/250000)⟩, ⟨18,6,true,(32649/200000)⟩, ⟨19,6,false,(203919/500000)⟩, ⟨21,11,false,(171841/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1661/10000),(424519/1000000)), ((152913/500000),(94433/200000)), ((87467/125000),(173077/200000)), ((57231/100000),(214201/250000)), ((272933/500000),(173077/200000)), ((78227/125000),(214239/250000)), ((32649/200000),(203919/500000)), ((20421/62500),(595859/1000000)), ((562591/1000000),(189529/250000)), ((21797/62500),(972471/2000000)), ((866099/1000000),1), ((1661/10000),(171841/500000)), ((107963/500000),(130071/250000)), ((877967/1000000),1)]
def cutGroup7 : List Cut := [⟨22,8,true,(562591/1000000)⟩, ⟨23,3,false,(214239/250000)⟩, ⟨24,4,false,(865729/1000000)⟩, ⟨25,0,true,(1661/10000)⟩, ⟨26,11,true,(1661/10000)⟩, ⟨27,2,false,(173077/200000)⟩, ⟨28,4,false,(173077/200000)⟩, ⟨29,3,false,(214201/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((83101/500000),(42009/100000)), ((152913/500000),(94433/200000)), ((87467/125000),(173077/200000)), ((572577/1000000),(214201/250000)), ((57231/100000),(173077/200000)), ((125263/200000),(214201/250000)), ((32649/200000),(203919/500000)), ((20421/62500),(595859/1000000)), ((562591/1000000),(189529/250000)), ((21797/62500),(972471/2000000)), ((866099/1000000),1), ((83101/500000),(171841/500000)), ((107963/500000),(130071/250000)), ((175641/200000),1)]
def cutGroup8 : List Cut := [⟨30,5,false,(214201/250000)⟩, ⟨31,5,true,(125263/200000)⟩, ⟨32,4,true,(57231/100000)⟩, ⟨0,0,true,(83101/500000)⟩, ⟨3,3,true,(572577/1000000)⟩, ⟨4,0,false,(42009/100000)⟩, ⟨4,13,true,(175641/200000)⟩, ⟨6,11,true,(83101/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((83101/500000),(42009/100000)), ((152913/500000),(470639/1000000)), ((175143/250000),(173067/200000)), ((572577/1000000),(214201/250000)), ((57231/100000),(173077/200000)), ((125263/200000),(428279/500000)), ((32649/200000),(203919/500000)), ((20421/62500),(73437/125000)), ((562591/1000000),(189529/250000)), ((21797/62500),(972471/2000000)), ((867197/1000000),1), ((83101/500000),(171841/500000)), ((217041/1000000),(259797/500000)), ((175641/200000),1)]
def cutGroup9 : List Cut := [⟨8,1,false,(470639/1000000)⟩, ⟨8,2,true,(175143/250000)⟩, ⟨9,12,true,(217041/1000000)⟩, ⟨10,2,false,(173067/200000)⟩, ⟨10,10,true,(867197/1000000)⟩, ⟨11,12,false,(259797/500000)⟩, ⟨12,5,false,(428279/500000)⟩, ⟨14,7,false,(73437/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((83101/500000),(42009/100000)), ((152913/500000),(470639/1000000)), ((175143/250000),(173067/200000)), ((572577/1000000),(214201/250000)), ((57231/100000),(173077/200000)), ((125263/200000),(428279/500000)), ((83721/500000),(254/625)), ((328227/1000000),(73437/125000)), ((56271/100000),(94719/125000)), ((348957/1000000),(972471/2000000)), ((867197/1000000),1), ((83101/500000),(42909/125000)), ((217041/1000000),(259797/500000)), ((175641/200000),1)]
def cutGroup10 : List Cut := [⟨15,7,true,(326941/1000000)⟩, ⟨16,9,true,(348957/1000000)⟩, ⟨33,7,true,(328227/1000000)⟩, ⟨17,8,false,(94719/125000)⟩, ⟨18,6,true,(83721/500000)⟩, ⟨19,6,false,(254/625)⟩, ⟨21,11,false,(42909/125000)⟩, ⟨22,8,true,(56271/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((166217/1000000),(42009/100000)), ((152913/500000),(470639/1000000)), ((175143/250000),(216321/250000)), ((572577/1000000),(107067/125000)), ((57231/100000),(216321/250000)), ((125263/200000),(107067/125000)), ((83721/500000),(254/625)), ((328227/1000000),(73437/125000)), ((56271/100000),(94719/125000)), ((348957/1000000),(972471/2000000)), ((867197/1000000),1), ((166217/1000000),(42909/125000)), ((217041/1000000),(259797/500000)), ((175641/200000),1)]
def cutGroup11 : List Cut := [⟨23,3,false,(428279/500000)⟩, ⟨24,4,false,(173067/200000)⟩, ⟨25,0,true,(166217/1000000)⟩, ⟨26,11,true,(166217/1000000)⟩, ⟨27,2,false,(216321/250000)⟩, ⟨28,4,false,(216321/250000)⟩, ⟨29,3,false,(107067/125000)⟩, ⟨30,5,false,(107067/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨31,5,true,(156597/250000)⟩, ⟨32,4,true,(572577/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  exact coordinate_bounds p hbox hs hstate91


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21854824641/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((228389161/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-12016946511/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-223417086723/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-70850698917/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-221904943071/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-140838656529/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3982383627/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-22821421461/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5474386237/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((6432301779/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-888194679/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-115516746393/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-28833127167/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((606094007/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3386554057/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((12728508361/20000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (306357045287/500000000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨148, false, (690319/1000000)⟩, ⟨145, false, (105043449331/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨139, false, (16218698307/25000000000)⟩, ⟨138, false, (7764962703/15625000000)⟩, ⟨137, false, (194809852593/500000000000)⟩, ⟨135, false, (216321/250000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨127, false, (535794346359/1000000000000)⟩, ⟨125, false, (20216666243/25000000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨237, false, (272028340359/1000000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨235, false, (279729/500000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨78, false, (640037/2000000)⟩, ⟨18, false, (690319/1000000)⟩, ⟨17, false, (65386325361/125000000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨29, false, (9824090119/20000000000)⟩, ⟨24, false, (312749254497/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (379388197/3125000000)⟩, ⟨145, true, (17933/125000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (50271031161/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨349, true, (31624240791/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨345, true, (33679/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (140838656529/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨249, true, (3383646057/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (41211929547/100000000000)⟩, ⟨38, true, (144142883749/1000000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2818133987/6250000000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨27, true, (14941861131/100000000000)⟩, ⟨25, true, (350164550967/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (306357045287/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((306357045287/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (192947650891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((192947650891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (690319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((690319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (105043449331/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((105043449331/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (96458343879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((96458343879/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (16218698307/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((16218698307/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (7764962703/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7764962703/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (194809852593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((194809852593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216321/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216321/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (89198713577/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((89198713577/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (107067/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((107067/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (18116285113/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((18116285113/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (294833554149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((294833554149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (21861453873/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((21861453873/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (535794346359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((535794346359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20216666243/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20216666243/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (19255538719/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((19255538719/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107067/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107067/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (279729/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((279729/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (272028340359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((272028340359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (29949744843/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((29949744843/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (279729/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((279729/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (833783/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((833783/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (640037/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((640037/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (690319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((690319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (65386325361/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((65386325361/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (833783/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((833783/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (18639655481/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((18639655481/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (690319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((690319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (690319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((690319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (15027765257/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((15027765257/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (80782444527/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((80782444527/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (201429075969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((201429075969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (149330496399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((149330496399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216321/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216321/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (99717467583/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((99717467583/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (9824090119/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((9824090119/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (312749254497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((312749254497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (23238664521/80000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-23238664521/80000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (379388197/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-379388197/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (17933/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-17933/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (50271031161/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-50271031161/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (14773491867/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-14773491867/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (31624240791/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-31624240791/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (144956550669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-144956550669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33679/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33679/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (140838656529/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-140838656529/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (118228906347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-118228906347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (3383646057/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-3383646057/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (41211929547/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-41211929547/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (144142883749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-144142883749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2818133987/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2818133987/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (144142883749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-144142883749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (14941861131/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-14941861131/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (350164550967/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-350164550967/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,6,9⟩
def clause : Clause := [[(1,[123, 169]), (-1,[126, 139]), (-1,[129, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (-1,[56, 146]), (1,[16, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 8 0 3 1 9
def clause : Clause := [[(-1,[13, 789]), (1,[139, 78]), (-1,[19, 378]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,6,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 2 3 1 9
def clause : Clause := [[(-1,[123, 789]), (1,[139, 278]), (-1,[129, 378]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 7 2 3 8 9
def clause : Clause := [[(-1,[238, 179]), (-1,[389, 127]), (1,[289, 137]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(1,[256, 49]), (-1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 2 3 1 6
def clause : Clause := [[(-1,[123, 467]), (-1,[136, 247]), (-1,[126, 347]), (1,[236, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [[(-1,[236, 569]), (1,[256, 369]), (-1,[269, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C89.terms (by
      have h := p.upper_area.2
      norm_num [C89.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C108.terms (by
      have h := p.upper_area.1
      norm_num [C108.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [96, 88, 71], ⟨24, true, (167709/500000)⟩⟩, ⟨.polynomial 1, [90, 87, 52], ⟨45, true, (76851/250000)⟩⟩, ⟨.polynomial 1, [32, 91, 88], ⟨456, false, (415111/1000000)⟩⟩, ⟨.polynomial 2, [23, 70, 60], ⟨236, false, (73299/250000)⟩⟩, ⟨.polynomial 3, [71, 69, 45], ⟨128, true, (163419/500000)⟩⟩, ⟨.polynomial 4, [50, 48, 45], ⟨158, true, (476483/1000000)⟩⟩, ⟨.polynomial 5, [5, 92, 103, 95, 36], ⟨26, true, (26517/250000)⟩⟩, ⟨.polynomial 6, [101, 93, 100, 96, 37], ⟨36, true, (177131/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (177131/1000000)⟩, ⟨26, true, (26517/250000)⟩, ⟨158, true, (476483/1000000)⟩, ⟨128, true, (163419/500000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨45, true, (76851/250000)⟩, ⟨24, true, (167709/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [97, 92, 95, 94, 38], ⟨68, true, (18817/125000)⟩⟩, ⟨.polynomial 8, [95, 86, 92, 0, 35], ⟨69, true, (94199/1000000)⟩⟩, ⟨.polynomial 9, [103, 71, 101, 73, 45], ⟨358, true, (105247/1000000)⟩⟩, ⟨.polynomial 10, [86, 72, 85, 73, 17], ⟨234, true, (160719/1000000)⟩⟩, ⟨.polynomial 11, [87, 65, 86, 68, 30], ⟨138, true, (172563/1000000)⟩⟩, ⟨.polynomial 12, [98, 2, 97, 71, 47], ⟨578, true, (54263/500000)⟩⟩, ⟨.polynomial 13, [64, 58, 63, 8, 17], ⟨589, true, (126047/1000000)⟩⟩, ⟨.polynomial 14, [107, 59, 95, 74, 20], ⟨15, true, (31177/250000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (31177/250000)⟩, ⟨589, true, (126047/1000000)⟩, ⟨578, true, (54263/500000)⟩, ⟨138, true, (172563/1000000)⟩, ⟨234, true, (160719/1000000)⟩, ⟨358, true, (105247/1000000)⟩, ⟨69, true, (94199/1000000)⟩, ⟨68, true, (18817/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [89, 73, 83, 78, 36], ⟨146, true, (247217/1000000)⟩⟩, ⟨.polynomial 16, [86, 74, 84, 76, 37], ⟨156, true, (206467/1000000)⟩⟩, ⟨.polynomial 17, [93, 62, 84, 77, 33], ⟨139, true, (235967/1000000)⟩⟩, ⟨.polynomial 18, [86, 0, 85, 76, 39], ⟨169, true, (49971/500000)⟩⟩, ⟨.polynomial 19, [93, 64, 86, 72, 35], ⟨149, true, (129309/1000000)⟩⟩, ⟨.polynomial 20, [110, 3, 107, 4, 18], ⟨16, true, (101641/1000000)⟩⟩, ⟨.polynomial 21, [107, 76, 100, 80, 54], ⟨579, true, (64407/500000)⟩⟩, ⟨.polynomial 22, [105, 61, 101, 63, 46], ⟨179, true, (162159/1000000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (162159/1000000)⟩, ⟨579, true, (64407/500000)⟩, ⟨16, true, (101641/1000000)⟩, ⟨149, true, (129309/1000000)⟩, ⟨169, true, (49971/500000)⟩, ⟨139, true, (235967/1000000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨146, true, (247217/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [103, 62, 102, 63, 47], ⟨679, true, (54053/500000)⟩⟩, ⟨.polynomial 24, [120, 78, 102, 99, 36], ⟨38, true, (144563/1000000)⟩⟩, ⟨.polynomial 25, [0, 76, 110, 87, 54], ⟨358, true, (112971/1000000)⟩⟩, ⟨.polynomial 26, [108, 65, 104, 67, 27], ⟨78, true, (29537/200000)⟩⟩, ⟨.polynomial 27, [108, 13, 105, 72, 28], ⟨59, true, (124469/1000000)⟩⟩, ⟨.polynomial 28, [104, 118, 86, 28, 96, 123, 58], ⟨236, true, (897/6250)⟩⟩, ⟨.polynomial 29, [70, 123, 85, 14, 17, 115, 56], ⟨137, true, (149061/1000000)⟩⟩, ⟨.polynomial 30, [76, 105, 71, 107, 17, 106, 32], ⟨237, true, (107853/1000000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (107853/1000000)⟩, ⟨137, true, (149061/1000000)⟩, ⟨236, true, (897/6250)⟩, ⟨59, true, (124469/1000000)⟩, ⟨78, true, (29537/200000)⟩, ⟨358, true, (112971/1000000)⟩, ⟨38, true, (144563/1000000)⟩, ⟨679, true, (54053/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [30, 89, 118, 94, 121, 91, 65], ⟨456, true, (230143/1000000)⟩⟩, ⟨.polynomial 31, [31, 90, 119, 95, 122, 92, 30], ⟨13, true, (331163/1000000)⟩⟩, ⟨.polynomial 32, [120, 3, 113, 93, 119, 91, 67], ⟨567, true, (158653/1000000)⟩⟩, ⟨.polynomial 33, [104, 89, 79, 3, 101, 93, 42], ⟨259, true, (205221/1000000)⟩⟩, ⟨.polynomial 34, [10, 16, 89, 14, 113, 93, 67], ⟨168, true, (26577/200000)⟩⟩, ⟨.polynomial 35, [11, 13, 90, 119, 127, 77, 59], ⟨137, true, (167441/1000000)⟩⟩, ⟨.polynomial 36, [110, 78, 86, 33, 109, 1, 40], ⟨267, true, (99521/1000000)⟩⟩, ⟨.polynomial 37, [5, 77, 119, 94, 129, 79, 62], ⟨139, true, (24303/100000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (24303/100000)⟩, ⟨267, true, (99521/1000000)⟩, ⟨137, true, (167441/1000000)⟩, ⟨168, true, (26577/200000)⟩, ⟨259, true, (205221/1000000)⟩, ⟨567, true, (158653/1000000)⟩, ⟨13, true, (331163/1000000)⟩, ⟨456, true, (230143/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (24303/100000)⟩, ⟨267, true, (99521/1000000)⟩, ⟨137, true, (167441/1000000)⟩, ⟨168, true, (26577/200000)⟩, ⟨259, true, (205221/1000000)⟩, ⟨567, true, (158653/1000000)⟩, ⟨456, true, (230143/1000000)⟩, ⟨237, true, (107853/1000000)⟩, ⟨236, true, (897/6250)⟩, ⟨59, true, (124469/1000000)⟩, ⟨78, true, (29537/200000)⟩, ⟨358, true, (112971/1000000)⟩, ⟨38, true, (144563/1000000)⟩, ⟨679, true, (54053/500000)⟩, ⟨179, true, (162159/1000000)⟩, ⟨579, true, (64407/500000)⟩, ⟨16, true, (101641/1000000)⟩, ⟨149, true, (129309/1000000)⟩, ⟨169, true, (49971/500000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨146, true, (247217/1000000)⟩, ⟨578, true, (54263/500000)⟩, ⟨234, true, (160719/1000000)⟩, ⟨69, true, (94199/1000000)⟩, ⟨68, true, (18817/125000)⟩, ⟨36, true, (177131/1000000)⟩, ⟨26, true, (26517/250000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨189, false, (306357045287/500000000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨137, false, (194809852593/500000000000)⟩, ⟨135, false, (216321/250000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨127, false, (535794346359/1000000000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨237, false, (272028340359/1000000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨235, false, (279729/500000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨18, false, (690319/1000000)⟩, ⟨17, false, (65386325361/125000000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨29, false, (9824090119/20000000000)⟩, ⟨24, false, (312749254497/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨349, true, (31624240791/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨345, true, (33679/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨249, true, (3383646057/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2818133987/6250000000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨27, true, (14941861131/100000000000)⟩, ⟨25, true, (350164550967/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 30, 31, 32, 33, 36, 37, 40, 41, 44, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 113, 114, 117, 119, 120, 124, 126, 128, 129, 133, 134, 135, 136, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [25, 16, 74], ⟨13, true, (92943/250000)⟩⟩, ⟨.polynomial 39, [96, 94, 7], ⟨45, true, (416143/1000000)⟩⟩, ⟨.polynomial 40, [97, 18, 22], ⟨14, true, (220929/500000)⟩⟩, ⟨.polynomial 41, [97, 13, 70], ⟨48, true, (66737/200000)⟩⟩, ⟨.polynomial 42, [97, 94, 9], ⟨57, true, (344653/1000000)⟩⟩, ⟨.polynomial 43, [21, 29, 8], ⟨18, true, (192531/500000)⟩⟩, ⟨.polynomial 44, [96, 29, 19], ⟨79, true, (59061/200000)⟩⟩, ⟨.polynomial 45, [14, 90, 82], ⟨235, true, (293853/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (293853/1000000)⟩, ⟨79, true, (59061/200000)⟩, ⟨18, true, (192531/500000)⟩, ⟨57, true, (344653/1000000)⟩, ⟨48, true, (66737/200000)⟩, ⟨14, true, (220929/500000)⟩, ⟨45, true, (416143/1000000)⟩, ⟨13, true, (92943/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [16, 90, 82], ⟨123, true, (4119/12500)⟩⟩, ⟨.polynomial 47, [95, 10, 78], ⟨246, true, (285521/1000000)⟩⟩, ⟨.polynomial 48, [92, 11, 74], ⟨127, true, (285521/1000000)⟩⟩, ⟨.polynomial 49, [93, 92, 29], ⟨129, true, (142971/500000)⟩⟩, ⟨.polynomial 50, [87, 85, 27], ⟨359, true, (157407/500000)⟩⟩, ⟨.polynomial 51, [45, 44, 76], ⟨138, false, (489537/1000000)⟩⟩, ⟨.polynomial 52, [19, 35, 76], ⟨568, true, (360179/1000000)⟩⟩, ⟨.polynomial 53, [78, 29, 76], ⟨189, true, (348159/1000000)⟩⟩]
def state6 : List Endpoint := [⟨189, true, (348159/1000000)⟩, ⟨568, true, (360179/1000000)⟩, ⟨138, false, (489537/1000000)⟩, ⟨359, true, (157407/500000)⟩, ⟨129, true, (142971/500000)⟩, ⟨127, true, (285521/1000000)⟩, ⟨246, true, (285521/1000000)⟩, ⟨123, true, (4119/12500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [9, 75], ⟨279, true, (153511/1000000)⟩⟩, ⟨.polynomial 55, [16, 65], ⟨37, true, (181673/1000000)⟩⟩, ⟨.polynomial 56, [15, 71], ⟨15, true, (11389/62500)⟩⟩, ⟨.polynomial 57, [10, 58], ⟨237, true, (78467/500000)⟩⟩, ⟨.polynomial 58, [28, 63], ⟨267, true, (26339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [81, 107, 115, 120, 33, 109, 99], ⟨378, true, (50333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [82, 108, 116, 121, 19, 109], ⟨147, true, (2111/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 104, 46, 49, 119, 15, 10], ⟨356, true, (374139/1000000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (374139/1000000)⟩, ⟨147, true, (2111/12500)⟩, ⟨378, true, (50333/500000)⟩, ⟨267, true, (26339/250000)⟩, ⟨237, true, (78467/500000)⟩, ⟨15, true, (11389/62500)⟩, ⟨37, true, (181673/1000000)⟩, ⟨279, true, (153511/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [83, 105, 47, 50, 6, 4, 97], ⟨367, true, (122049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [84, 106, 48, 51, 37, 113, 97], ⟨368, true, (71463/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [83, 101, 21, 8, 25, 59], ⟨137, false, (193837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [84, 102, 22, 9, 119, 38], ⟨578, true, (29897/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 102, 44, 53, 38, 6, 91], ⟨678, true, (51409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 103, 45, 54, 22, 102, 43], ⟨679, true, (72503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 104, 46, 55, 119, 102, 14], ⟨689, true, (364121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [84, 37, 124, 126, 27, 123], ⟨68, true, (39749/250000)⟩⟩]
def state8 : List Endpoint := [⟨68, true, (39749/250000)⟩, ⟨689, true, (364121/1000000)⟩, ⟨679, true, (72503/500000)⟩, ⟨678, true, (51409/500000)⟩, ⟨578, true, (29897/250000)⟩, ⟨137, false, (193837/500000)⟩, ⟨368, true, (71463/500000)⟩, ⟨367, true, (122049/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [85, 38, 125, 127, 89, 112], ⟨356, false, (5767/10000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [86, 39, 126, 128, 82, 104], ⟨568, false, (2807/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [83, 19, 2, 127, 43, 123], ⟨69, true, (101143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 20, 3, 128, 126, 100, 19], ⟨169, true, (6073/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [85, 8, 46, 31, 45, 125], ⟨79, true, (154459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 9, 47, 32, 128, 102, 21], ⟨179, true, (24809/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 41, 6, 54, 139, 29, 126], ⟨236, true, (5899/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [85, 8, 4, 7, 37, 110, 109], ⟨456, true, (234119/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (234119/1000000)⟩, ⟨236, true, (5899/40000)⟩, ⟨179, true, (24809/125000)⟩, ⟨79, true, (154459/500000)⟩, ⟨169, true, (6073/50000)⟩, ⟨69, true, (101143/1000000)⟩, ⟨568, false, (2807/5000)⟩, ⟨356, false, (5767/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, true, (234119/1000000)⟩, ⟨236, true, (5899/40000)⟩, ⟨179, true, (24809/125000)⟩, ⟨79, true, (154459/500000)⟩, ⟨169, true, (6073/50000)⟩, ⟨69, true, (101143/1000000)⟩, ⟨568, false, (2807/5000)⟩, ⟨356, false, (5767/10000)⟩, ⟨689, true, (364121/1000000)⟩, ⟨679, true, (72503/500000)⟩, ⟨678, true, (51409/500000)⟩, ⟨578, true, (29897/250000)⟩, ⟨137, false, (193837/500000)⟩, ⟨368, true, (71463/500000)⟩, ⟨367, true, (122049/1000000)⟩, ⟨356, true, (374139/1000000)⟩, ⟨147, true, (2111/12500)⟩, ⟨267, true, (26339/250000)⟩, ⟨237, true, (78467/500000)⟩, ⟨15, true, (11389/62500)⟩, ⟨279, true, (153511/1000000)⟩, ⟨138, false, (489537/1000000)⟩, ⟨359, true, (157407/500000)⟩, ⟨129, true, (142971/500000)⟩, ⟨127, true, (285521/1000000)⟩, ⟨246, true, (285521/1000000)⟩, ⟨123, true, (4119/12500)⟩, ⟨18, true, (192531/500000)⟩, ⟨57, true, (344653/1000000)⟩, ⟨45, true, (416143/1000000)⟩, ⟨139, true, (24303/100000)⟩, ⟨137, true, (167441/1000000)⟩, ⟨259, true, (205221/1000000)⟩, ⟨567, true, (158653/1000000)⟩, ⟨78, true, (29537/200000)⟩, ⟨38, true, (144563/1000000)⟩, ⟨149, true, (129309/1000000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨146, true, (247217/1000000)⟩, ⟨234, true, (160719/1000000)⟩, ⟨36, true, (177131/1000000)⟩, ⟨26, true, (26517/250000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨189, false, (306357045287/500000000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨135, false, (216321/250000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨235, false, (279729/500000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨18, false, (690319/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨29, false, (9824090119/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨349, true, (31624240791/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨249, true, (3383646057/8000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2818133987/6250000000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨25, true, (350164550967/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 34, 35, 38, 40, 42, 44, 45, 50, 52, 57, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 71, 3, 34, 29, 78, 77], ⟨457, true, (129043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [57, 82, 89, 2, 40, 55], ⟨246, false, (6161/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [58, 83, 90, 3, 93, 86, 38], ⟨469, true, (222577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 84, 91, 4, 35, 25, 76], ⟨569, true, (157827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 20, 28, 96, 43, 90], ⟨347, true, (23661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [3, 81, 22, 97, 98, 43], ⟨147, true, (35519/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [4, 82, 23, 98, 97, 3], ⟨479, true, (121803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 0, 27, 99, 101, 92, 86], ⟨378, true, (57729/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (57729/500000)⟩, ⟨479, true, (121803/1000000)⟩, ⟨147, true, (35519/200000)⟩, ⟨347, true, (23661/250000)⟩, ⟨569, true, (157827/1000000)⟩, ⟨469, true, (222577/1000000)⟩, ⟨246, false, (6161/12500)⟩, ⟨457, true, (129043/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 2, 39, 3, 30, 85, 81], ⟨579, true, (138991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 2, 89, 4, 35, 102, 32], ⟨127, true, (346561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 3, 90, 5, 11, 35, 97], ⟨267, true, (127389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 4, 91, 6, 92, 49, 15], ⟨167, true, (116873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [19, 45, 26, 94, 97, 90, 87], ⟨478, true, (61497/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 85, 24, 87, 28, 94, 26], ⟨367, true, (145667/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [20, 24, 25, 47, 118, 55, 117], ⟨27, true, (161533/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [21, 25, 26, 48, 116, 55, 50], ⟨37, true, (252127/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (252127/1000000)⟩, ⟨27, true, (161533/1000000)⟩, ⟨367, true, (145667/1000000)⟩, ⟨478, true, (61497/500000)⟩, ⟨167, true, (116873/1000000)⟩, ⟨267, true, (127389/1000000)⟩, ⟨127, true, (346561/1000000)⟩, ⟨579, true, (138991/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, true, (252127/1000000)⟩, ⟨27, true, (161533/1000000)⟩, ⟨367, true, (145667/1000000)⟩, ⟨478, true, (61497/500000)⟩, ⟨167, true, (116873/1000000)⟩, ⟨267, true, (127389/1000000)⟩, ⟨127, true, (346561/1000000)⟩, ⟨579, true, (138991/1000000)⟩, ⟨378, true, (57729/500000)⟩, ⟨569, true, (157827/1000000)⟩, ⟨246, false, (6161/12500)⟩, ⟨457, true, (129043/1000000)⟩, ⟨456, true, (234119/1000000)⟩, ⟨236, true, (5899/40000)⟩, ⟨179, true, (24809/125000)⟩, ⟨169, true, (6073/50000)⟩, ⟨69, true, (101143/1000000)⟩, ⟨568, false, (2807/5000)⟩, ⟨356, false, (5767/10000)⟩, ⟨689, true, (364121/1000000)⟩, ⟨679, true, (72503/500000)⟩, ⟨678, true, (51409/500000)⟩, ⟨137, false, (193837/500000)⟩, ⟨237, true, (78467/500000)⟩, ⟨15, true, (11389/62500)⟩, ⟨138, false, (489537/1000000)⟩, ⟨18, true, (192531/500000)⟩, ⟨57, true, (344653/1000000)⟩, ⟨139, true, (24303/100000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨146, true, (247217/1000000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨189, false, (306357045287/500000000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨135, false, (216321/250000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨235, false, (279729/500000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨18, false, (690319/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨29, false, (9824090119/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (2818133987/6250000000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨25, true, (350164550967/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 34, 35, 37, 43, 44, 46, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [33, 60, 14, 61, 26, 79], ⟨78, true, (20473/125000)⟩⟩, ⟨.polynomial 59, [81, 3], ⟨35, true, (745517/1000000)⟩⟩, ⟨.polynomial 60, [82, 23], ⟨58, true, (175667/250000)⟩⟩, ⟨.polynomial 61, [83, 24], ⟨89, true, (175667/250000)⟩⟩, ⟨.polynomial 62, [68, 8], ⟨124, true, (716723/1000000)⟩⟩, ⟨.polynomial 0, [6, 88, 82], ⟨24, true, (347533/1000000)⟩⟩, ⟨.polynomial 1, [90, 88, 18], ⟨45, true, (420119/1000000)⟩⟩, ⟨.polynomial 63, [90, 6, 10], ⟨48, true, (189889/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (189889/500000)⟩, ⟨45, true, (420119/1000000)⟩, ⟨24, true, (347533/1000000)⟩, ⟨124, true, (716723/1000000)⟩, ⟨89, true, (175667/250000)⟩, ⟨58, true, (175667/250000)⟩, ⟨35, true, (745517/1000000)⟩, ⟨78, true, (20473/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [88, 24, 28], ⟨79, true, (339149/1000000)⟩⟩, ⟨.polynomial 65, [32, 84, 78], ⟨235, true, (171467/500000)⟩⟩, ⟨.polynomial 2, [23, 84, 78], ⟨123, true, (13339/40000)⟩⟩, ⟨.polynomial 66, [88, 86, 22], ⟨245, true, (315043/1000000)⟩⟩, ⟨.polynomial 67, [89, 17, 76], ⟨246, true, (313389/1000000)⟩⟩, ⟨.polynomial 68, [87, 86, 28], ⟨129, true, (15373/50000)⟩⟩, ⟨.polynomial 69, [83, 81, 21], ⟨359, true, (324991/1000000)⟩⟩, ⟨.polynomial 70, [23, 82, 75], ⟨389, true, (150729/500000)⟩⟩]
def state13 : List Endpoint := [⟨389, true, (150729/500000)⟩, ⟨359, true, (324991/1000000)⟩, ⟨129, true, (15373/50000)⟩, ⟨246, true, (313389/1000000)⟩, ⟨245, true, (315043/1000000)⟩, ⟨123, true, (13339/40000)⟩, ⟨235, true, (171467/500000)⟩, ⟨79, true, (339149/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [80, 19, 37], ⟨468, true, (79703/250000)⟩⟩, ⟨.polynomial 72, [78, 31, 77], ⟨189, true, (48059/125000)⟩⟩, ⟨.polynomial 5, [12, 100, 105, 102, 71], ⟨26, true, (107943/1000000)⟩⟩, ⟨.polynomial 6, [104, 101, 17, 103, 72], ⟨36, true, (92551/500000)⟩⟩, ⟨.polynomial 7, [104, 17, 12, 102, 73], ⟨68, true, (167469/1000000)⟩⟩, ⟨.polynomial 10, [10, 92, 99, 93, 46], ⟨234, true, (2711/15625)⟩⟩, ⟨.polynomial 11, [11, 6, 100, 50, 47], ⟨239, true, (62881/250000)⟩⟩, ⟨.polynomial 11, [12, 7, 101, 51, 67], ⟨138, true, (27511/125000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (27511/125000)⟩, ⟨239, true, (62881/250000)⟩, ⟨234, true, (2711/15625)⟩, ⟨68, true, (167469/1000000)⟩, ⟨36, true, (92551/500000)⟩, ⟨26, true, (107943/1000000)⟩, ⟨189, true, (48059/125000)⟩, ⟨468, true, (79703/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [19, 88, 101, 54, 34], ⟨147, true, (90941/500000)⟩⟩, ⟨.polynomial 74, [23, 87, 49, 10, 61], ⟨59, true, (18571/125000)⟩⟩, ⟨.polynomial 15, [21, 94, 100, 98, 71], ⟨146, true, (251627/1000000)⟩⟩, ⟨.polynomial 20, [111, 56, 109, 0, 59], ⟨16, true, (102629/1000000)⟩⟩, ⟨.polynomial 75, [110, 47, 7, 37, 45], ⟨69, true, (537/5000)⟩⟩, ⟨.polynomial 76, [56, 37, 28, 98, 84], ⟨578, true, (68293/500000)⟩⟩, ⟨.polynomial 21, [57, 97, 21, 99, 85], ⟨579, true, (4933/31250)⟩⟩, ⟨.polynomial 24, [117, 15, 27, 109, 70], ⟨38, true, (75071/500000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (75071/500000)⟩, ⟨579, true, (4933/31250)⟩, ⟨578, true, (68293/500000)⟩, ⟨69, true, (537/5000)⟩, ⟨16, true, (102629/1000000)⟩, ⟨146, true, (251627/1000000)⟩, ⟨59, true, (18571/125000)⟩, ⟨147, true, (90941/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [0, 98, 29, 103, 83], ⟨358, true, (11489/100000)⟩⟩, ⟨.polynomial 28, [22, 117, 101, 27, 107, 118, 85], ⟨236, true, (152491/1000000)⟩⟩, ⟨.polynomial 29, [95, 32, 42, 58, 10, 61, 83], ⟨137, true, (199363/1000000)⟩⟩, ⟨.polynomial 77, [33, 108, 20, 16, 9, 1, 89], ⟨256, true, (157297/1000000)⟩⟩, ⟨.polynomial 78, [116, 3, 57, 34, 15, 105, 54], ⟨78, true, (178449/1000000)⟩⟩, ⟨.polynomial 31, [30, 105, 119, 109, 121, 107, 93], ⟨456, true, (61923/250000)⟩⟩, ⟨.polynomial 32, [120, 3, 118, 108, 65, 106, 94], ⟨567, true, (88353/500000)⟩⟩, ⟨.polynomial 79, [32, 47, 105, 39, 31, 108, 88], ⟨347, true, (64329/500000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (64329/500000)⟩, ⟨567, true, (88353/500000)⟩, ⟨456, true, (61923/250000)⟩, ⟨78, true, (178449/1000000)⟩, ⟨256, true, (157297/1000000)⟩, ⟨137, true, (199363/1000000)⟩, ⟨236, true, (152491/1000000)⟩, ⟨358, true, (11489/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [116, 107, 102, 63, 26, 109, 62], ⟨259, true, (224853/1000000)⟩⟩, ⟨.polynomial 34, [9, 56, 25, 13, 37, 109, 95], ⟨168, true, (70883/500000)⟩⟩, ⟨.polynomial 80, [20, 103, 113, 48, 120, 17, 64], ⟨248, true, (168391/1000000)⟩⟩, ⟨.polynomial 81, [21, 104, 38, 51, 32, 46, 81], ⟨278, true, (32667/200000)⟩⟩, ⟨.polynomial 82, [33, 104, 30, 52, 21, 105, 84], ⟨139, true, (30493/100000)⟩⟩, ⟨.polynomial 83, [38, 105, 111, 36, 37, 14, 94], ⟨479, true, (15659/100000)⟩⟩, ⟨.polynomial 84, [36, 60, 122, 113, 35, 15, 82], ⟨279, true, (47581/250000)⟩⟩, ⟨.polynomial 85, [28, 129, 11], ⟨25, true, (2239/6250)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (2239/6250)⟩, ⟨279, true, (47581/250000)⟩, ⟨479, true, (15659/100000)⟩, ⟨139, true, (30493/100000)⟩, ⟨278, true, (32667/200000)⟩, ⟨248, true, (168391/1000000)⟩, ⟨168, true, (70883/500000)⟩, ⟨259, true, (224853/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨25, true, (2239/6250)⟩, ⟨279, true, (47581/250000)⟩, ⟨479, true, (15659/100000)⟩, ⟨139, true, (30493/100000)⟩, ⟨278, true, (32667/200000)⟩, ⟨248, true, (168391/1000000)⟩, ⟨168, true, (70883/500000)⟩, ⟨259, true, (224853/1000000)⟩, ⟨347, true, (64329/500000)⟩, ⟨567, true, (88353/500000)⟩, ⟨456, true, (61923/250000)⟩, ⟨78, true, (178449/1000000)⟩, ⟨256, true, (157297/1000000)⟩, ⟨236, true, (152491/1000000)⟩, ⟨38, true, (75071/500000)⟩, ⟨579, true, (4933/31250)⟩, ⟨578, true, (68293/500000)⟩, ⟨69, true, (537/5000)⟩, ⟨16, true, (102629/1000000)⟩, ⟨146, true, (251627/1000000)⟩, ⟨59, true, (18571/125000)⟩, ⟨234, true, (2711/15625)⟩, ⟨36, true, (92551/500000)⟩, ⟨26, true, (107943/1000000)⟩, ⟨189, true, (48059/125000)⟩, ⟨468, true, (79703/250000)⟩, ⟨389, true, (150729/500000)⟩, ⟨129, true, (15373/50000)⟩, ⟨246, true, (313389/1000000)⟩, ⟨245, true, (315043/1000000)⟩, ⟨235, true, (171467/500000)⟩, ⟨24, true, (347533/1000000)⟩, ⟨124, true, (716723/1000000)⟩, ⟨89, true, (175667/250000)⟩, ⟨58, true, (175667/250000)⟩, ⟨35, true, (745517/1000000)⟩, ⟨37, true, (252127/1000000)⟩, ⟨367, true, (145667/1000000)⟩, ⟨478, true, (61497/500000)⟩, ⟨378, true, (57729/500000)⟩, ⟨179, true, (24809/125000)⟩, ⟨568, false, (2807/5000)⟩, ⟨679, true, (72503/500000)⟩, ⟨678, true, (51409/500000)⟩, ⟨137, false, (193837/500000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨235, false, (279729/500000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨18, false, (690319/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨29, false, (9824090119/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 26, 28, 29, 30, 31, 32, 34, 35, 36, 38, 42, 43, 44, 45, 46, 48, 50, 51, 56, 62, 65, 68, 69, 70, 77, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 134, 136] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 86, [36, 95, 8], ⟨34, true, (94757/200000)⟩⟩, ⟨.polynomial 38, [23, 19, 82], ⟨13, true, (380731/1000000)⟩⟩, ⟨.polynomial 39, [98, 96, 12], ⟨45, true, (108423/250000)⟩⟩, ⟨.polynomial 40, [99, 21, 22], ⟨14, true, (55907/125000)⟩⟩, ⟨.polynomial 41, [99, 15, 42], ⟨48, true, (394443/1000000)⟩⟩, ⟨.polynomial 42, [99, 97, 14], ⟨57, true, (181353/500000)⟩⟩, ⟨.polynomial 44, [98, 23, 48], ⟨79, true, (172703/500000)⟩⟩, ⟨.polynomial 87, [18, 67, 80], ⟨79, false, (281167/500000)⟩⟩]
def state18 : List Endpoint := [⟨79, false, (281167/500000)⟩, ⟨79, true, (172703/500000)⟩, ⟨57, true, (181353/500000)⟩, ⟨48, true, (394443/1000000)⟩, ⟨14, true, (55907/125000)⟩, ⟨45, true, (108423/250000)⟩, ⟨13, true, (380731/1000000)⟩, ⟨34, true, (94757/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [21, 95, 89], ⟨123, true, (338491/1000000)⟩⟩, ⟨.polynomial 50, [91, 89, 24], ⟨359, true, (21491/62500)⟩⟩, ⟨.polynomial 51, [54, 59, 84], ⟨138, false, (487591/1000000)⟩⟩, ⟨.polynomial 52, [20, 27, 54], ⟨568, true, (41611/100000)⟩⟩, ⟨.polynomial 56, [8, 78], ⟨15, true, (3689/20000)⟩⟩, ⟨.polynomial 88, [42, 72], ⟨345, true, (4461/31250)⟩⟩, ⟨.polynomial 89, [0], ⟨135, false, (26789/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 101, 32, 38, 50, 45, 5], ⟨356, true, (419357/1000000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (419357/1000000)⟩, ⟨135, false, (26789/31250)⟩, ⟨345, true, (4461/31250)⟩, ⟨15, true, (3689/20000)⟩, ⟨568, true, (41611/100000)⟩, ⟨138, false, (487591/1000000)⟩, ⟨359, true, (21491/62500)⟩, ⟨123, true, (338491/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [86, 98, 10, 52, 14, 1], ⟨137, false, (182427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [87, 99, 11, 53, 37, 7], ⟨579, true, (20013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 99, 36, 40, 11, 98, 58], ⟨679, true, (82491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 100, 37, 41, 52, 45, 43], ⟨689, true, (389649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [86, 30, 114, 116, 51, 20], ⟨26, true, (13649/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [87, 31, 115, 117, 20, 56], ⟨36, true, (94321/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [88, 32, 116, 118, 17, 56], ⟨68, true, (84869/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [89, 33, 117, 119, 93, 9], ⟨356, false, (17983/31250)⟩⟩]
def state20 : List Endpoint := [⟨356, false, (17983/31250)⟩, ⟨68, true, (84869/500000)⟩, ⟨36, true, (94321/500000)⟩, ⟨26, true, (13649/125000)⟩, ⟨689, true, (389649/1000000)⟩, ⟨679, true, (82491/500000)⟩, ⟨579, true, (20013/125000)⟩, ⟨137, false, (182427/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [86, 12, 1, 118, 44, 57], ⟨69, true, (5431/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [87, 13, 2, 119, 118, 100, 49], ⟨169, true, (12551/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 42, 37, 20, 119, 101, 50], ⟨179, true, (219793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [88, 33, 4, 45, 125, 18, 118], ⟨236, true, (76681/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [20, 9, 3, 120, 42, 67, 54], ⟨368, true, (78197/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [89, 9, 4, 6, 26, 108, 107], ⟨456, true, (126107/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [88, 111, 117, 2, 51, 86], ⟨246, false, (490399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [89, 112, 118, 3, 38, 21, 106], ⟨569, true, (83637/500000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (83637/500000)⟩, ⟨246, false, (490399/1000000)⟩, ⟨456, true, (126107/500000)⟩, ⟨368, true, (78197/500000)⟩, ⟨236, true, (76681/500000)⟩, ⟨179, true, (219793/1000000)⟩, ⟨169, true, (12551/100000)⟩, ⟨69, true, (5431/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨569, true, (83637/500000)⟩, ⟨246, false, (490399/1000000)⟩, ⟨456, true, (126107/500000)⟩, ⟨368, true, (78197/500000)⟩, ⟨236, true, (76681/500000)⟩, ⟨179, true, (219793/1000000)⟩, ⟨169, true, (12551/100000)⟩, ⟨69, true, (5431/50000)⟩, ⟨356, false, (17983/31250)⟩, ⟨68, true, (84869/500000)⟩, ⟨36, true, (94321/500000)⟩, ⟨26, true, (13649/125000)⟩, ⟨689, true, (389649/1000000)⟩, ⟨679, true, (82491/500000)⟩, ⟨579, true, (20013/125000)⟩, ⟨137, false, (182427/500000)⟩, ⟨356, true, (419357/1000000)⟩, ⟨135, false, (26789/31250)⟩, ⟨345, true, (4461/31250)⟩, ⟨15, true, (3689/20000)⟩, ⟨138, false, (487591/1000000)⟩, ⟨123, true, (338491/1000000)⟩, ⟨57, true, (181353/500000)⟩, ⟨25, true, (2239/6250)⟩, ⟨279, true, (47581/250000)⟩, ⟨479, true, (15659/100000)⟩, ⟨139, true, (30493/100000)⟩, ⟨278, true, (32667/200000)⟩, ⟨248, true, (168391/1000000)⟩, ⟨347, true, (64329/500000)⟩, ⟨567, true, (88353/500000)⟩, ⟨256, true, (157297/1000000)⟩, ⟨38, true, (75071/500000)⟩, ⟨578, true, (68293/500000)⟩, ⟨146, true, (251627/1000000)⟩, ⟨468, true, (79703/250000)⟩, ⟨389, true, (150729/500000)⟩, ⟨129, true, (15373/50000)⟩, ⟨246, true, (313389/1000000)⟩, ⟨235, true, (171467/500000)⟩, ⟨124, true, (716723/1000000)⟩, ⟨58, true, (175667/250000)⟩, ⟨35, true, (745517/1000000)⟩, ⟨367, true, (145667/1000000)⟩, ⟨378, true, (57729/500000)⟩, ⟨568, false, (2807/5000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 32, 33, 34, 35, 36, 37, 40, 41, 44, 46, 48, 51, 57, 58, 59, 60, 62, 64, 66, 67, 69, 71, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 79, 85, 4, 27, 44, 72], ⟨678, true, (3469/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 26, 25, 89, 90, 83, 37], ⟨378, true, (11817/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 27, 80, 31, 23, 42, 39], ⟨127, true, (367607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 28, 81, 32, 7, 41, 87], ⟨267, true, (16871/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 29, 82, 33, 83, 38, 10], ⟨167, true, (59767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [13, 35, 48, 85, 87, 82, 40], ⟨478, true, (129493/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [55, 78, 39, 80, 45, 27, 95], ⟨237, true, (83281/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 79, 40, 81, 23, 86, 10], ⟨367, true, (31237/200000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (31237/200000)⟩, ⟨237, true, (83281/500000)⟩, ⟨478, true, (129493/1000000)⟩, ⟨167, true, (59767/500000)⟩, ⟨267, true, (16871/125000)⟩, ⟨127, true, (367607/1000000)⟩, ⟨378, true, (11817/100000)⟩, ⟨678, true, (3469/31250)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [53, 7, 41, 38, 31, 19, 103], ⟨27, true, (84719/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [54, 8, 42, 39, 51, 19, 41], ⟨37, true, (138617/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [55, 9, 43, 40, 51, 19], ⟨78, true, (180237/1000000)⟩⟩, ⟨.polynomial 59, [101, 3], ⟨35, true, (151207/200000)⟩⟩, ⟨.polynomial 60, [102, 11], ⟨58, true, (355429/500000)⟩⟩, ⟨.polynomial 61, [103, 12], ⟨89, true, (355429/500000)⟩⟩, ⟨.polynomial 62, [89, 9], ⟨124, true, (89923/125000)⟩⟩, ⟨.polynomial 0, [6, 108, 103], ⟨24, true, (177719/500000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (177719/500000)⟩, ⟨124, true, (89923/125000)⟩, ⟨89, true, (355429/500000)⟩, ⟨58, true, (355429/500000)⟩, ⟨35, true, (151207/200000)⟩, ⟨78, true, (180237/1000000)⟩, ⟨37, true, (138617/500000)⟩, ⟨27, true, (84719/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 90, [27, 108, 47], ⟨25, true, (359489/1000000)⟩⟩, ⟨.polynomial 91, [7, 110, 46], ⟨34, true, (124723/250000)⟩⟩, ⟨.polynomial 1, [112, 110, 20], ⟨45, true, (219107/500000)⟩⟩, ⟨.polynomial 63, [112, 8, 13], ⟨48, true, (40273/100000)⟩⟩, ⟨.polynomial 64, [110, 27, 33], ⟨79, true, (183301/500000)⟩⟩, ⟨.polynomial 65, [14, 107, 101], ⟨235, true, (176281/500000)⟩⟩, ⟨.polynomial 2, [26, 107, 101], ⟨123, true, (169681/500000)⟩⟩, ⟨.polynomial 67, [111, 19, 98], ⟨246, true, (40121/125000)⟩⟩]
def state24 : List Endpoint := [⟨246, true, (40121/125000)⟩, ⟨123, true, (169681/500000)⟩, ⟨235, true, (176281/500000)⟩, ⟨79, true, (183301/500000)⟩, ⟨48, true, (40273/100000)⟩, ⟨45, true, (219107/500000)⟩, ⟨34, true, (124723/250000)⟩, ⟨25, true, (359489/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 68, [109, 108, 30], ⟨129, true, (31151/100000)⟩⟩, ⟨.polynomial 69, [105, 103, 39], ⟨359, true, (43263/125000)⟩⟩, ⟨.polynomial 70, [24, 104, 97], ⟨389, true, (30417/100000)⟩⟩, ⟨.polynomial 71, [102, 21, 26], ⟨468, true, (333501/1000000)⟩⟩, ⟨.polynomial 72, [100, 33, 99], ⟨189, true, (405793/1000000)⟩⟩, ⟨.polynomial 5, [13, 121, 12, 123, 94], ⟨26, true, (6913/62500)⟩⟩, ⟨.polynomial 6, [12, 122, 18, 124, 95], ⟨36, true, (97077/500000)⟩⟩, ⟨.polynomial 7, [125, 18, 11, 123, 96], ⟨68, true, (172287/1000000)⟩⟩]
def state25 : List Endpoint := [⟨68, true, (172287/1000000)⟩, ⟨36, true, (97077/500000)⟩, ⟨26, true, (6913/62500)⟩, ⟨189, true, (405793/1000000)⟩, ⟨468, true, (333501/1000000)⟩, ⟨389, true, (30417/100000)⟩, ⟨359, true, (43263/125000)⟩, ⟨129, true, (31151/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 92, [9, 60, 121, 17, 87], ⟨234, true, (177321/1000000)⟩⟩, ⟨.polynomial 9, [21, 115, 65, 51, 103], ⟨358, true, (23001/200000)⟩⟩, ⟨.polynomial 11, [11, 7, 123, 60, 54], ⟨239, true, (269861/1000000)⟩⟩, ⟨.polynomial 11, [12, 8, 124, 61, 93], ⟨138, true, (47039/200000)⟩⟩, ⟨.polynomial 73, [21, 111, 124, 70, 37], ⟨147, true, (184143/1000000)⟩⟩, ⟨.polynomial 93, [25, 114, 18, 3, 98], ⟨345, true, (144771/1000000)⟩⟩, ⟨.polynomial 74, [26, 111, 57, 12, 55], ⟨59, true, (156489/1000000)⟩⟩, ⟨.polynomial 15, [24, 118, 124, 122, 98], ⟨146, true, (15759/62500)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (15759/62500)⟩, ⟨59, true, (156489/1000000)⟩, ⟨345, true, (144771/1000000)⟩, ⟨147, true, (184143/1000000)⟩, ⟨138, true, (47039/200000)⟩, ⟨239, true, (269861/1000000)⟩, ⟨358, true, (23001/200000)⟩, ⟨234, true, (177321/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨146, true, (15759/62500)⟩, ⟨59, true, (156489/1000000)⟩, ⟨345, true, (144771/1000000)⟩, ⟨147, true, (184143/1000000)⟩, ⟨138, true, (47039/200000)⟩, ⟨239, true, (269861/1000000)⟩, ⟨234, true, (177321/1000000)⟩, ⟨68, true, (172287/1000000)⟩, ⟨36, true, (97077/500000)⟩, ⟨26, true, (6913/62500)⟩, ⟨189, true, (405793/1000000)⟩, ⟨468, true, (333501/1000000)⟩, ⟨389, true, (30417/100000)⟩, ⟨359, true, (43263/125000)⟩, ⟨129, true, (31151/100000)⟩, ⟨246, true, (40121/125000)⟩, ⟨123, true, (169681/500000)⟩, ⟨235, true, (176281/500000)⟩, ⟨79, true, (183301/500000)⟩, ⟨48, true, (40273/100000)⟩, ⟨45, true, (219107/500000)⟩, ⟨34, true, (124723/250000)⟩, ⟨24, true, (177719/500000)⟩, ⟨124, true, (89923/125000)⟩, ⟨89, true, (355429/500000)⟩, ⟨58, true, (355429/500000)⟩, ⟨35, true, (151207/200000)⟩, ⟨78, true, (180237/1000000)⟩, ⟨37, true, (138617/500000)⟩, ⟨367, true, (31237/200000)⟩, ⟨237, true, (83281/500000)⟩, ⟨478, true, (129493/1000000)⟩, ⟨127, true, (367607/1000000)⟩, ⟨378, true, (11817/100000)⟩, ⟨678, true, (3469/31250)⟩, ⟨569, true, (83637/500000)⟩, ⟨456, true, (126107/500000)⟩, ⟨368, true, (78197/500000)⟩, ⟨179, true, (219793/1000000)⟩, ⟨356, false, (17983/31250)⟩, ⟨689, true, (389649/1000000)⟩, ⟨679, true, (82491/500000)⟩, ⟨137, false, (182427/500000)⟩, ⟨135, false, (26789/31250)⟩, ⟨15, true, (3689/20000)⟩, ⟨57, true, (181353/500000)⟩, ⟨568, false, (2807/5000)⟩, ⟨156, true, (206467/1000000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (14773491867/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 42, 43, 45, 48, 52, 53, 55, 57, 59, 62, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [95, 47, 93, 0, 49], ⟨16, true, (20549/200000)⟩⟩, ⟨.polynomial 75, [94, 41, 8, 36, 47], ⟨69, true, (57941/500000)⟩⟩, ⟨.polynomial 76, [47, 35, 29, 83, 70], ⟨578, true, (37/250)⟩⟩, ⟨.polynomial 21, [48, 82, 21, 84, 71], ⟨579, true, (168361/1000000)⟩⟩, ⟨.polynomial 24, [100, 16, 28, 94, 58], ⟨38, true, (151733/1000000)⟩⟩, ⟨.polynomial 25, [0, 83, 30, 88, 69], ⟨358, true, (7263/62500)⟩⟩, ⟨.polynomial 28, [22, 101, 86, 28, 92, 27, 71], ⟨236, true, (80407/500000)⟩⟩, ⟨.polynomial 29, [80, 33, 40, 51, 11, 52, 69], ⟨137, true, (106391/500000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (106391/500000)⟩, ⟨236, true, (80407/500000)⟩, ⟨358, true, (7263/62500)⟩, ⟨38, true, (151733/1000000)⟩, ⟨579, true, (168361/1000000)⟩, ⟨578, true, (37/250)⟩, ⟨69, true, (57941/500000)⟩, ⟨16, true, (20549/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [34, 93, 21, 17, 9, 1, 75], ⟨256, true, (82789/500000)⟩⟩, ⟨.polynomial 78, [100, 3, 43, 35, 16, 90, 48], ⟨78, true, (96233/500000)⟩⟩, ⟨.polynomial 32, [103, 2, 101, 92, 55, 90, 79], ⟨567, true, (90803/500000)⟩⟩, ⟨.polynomial 79, [31, 44, 89, 39, 30, 92, 73], ⟨347, true, (2759/20000)⟩⟩, ⟨.polynomial 33, [100, 91, 86, 42, 26, 93, 54], ⟨259, true, (242403/1000000)⟩⟩, ⟨.polynomial 80, [19, 86, 96, 45, 103, 16, 55], ⟨248, true, (185837/1000000)⟩⟩, ⟨.polynomial 94, [104, 52, 26, 46, 19, 87, 68], ⟨137, true, (108571/500000)⟩⟩, ⟨.polynomial 95, [41, 49, 96, 22, 60, 52, 61], ⟨37, true, (69769/250000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (69769/250000)⟩, ⟨137, true, (108571/500000)⟩, ⟨248, true, (185837/1000000)⟩, ⟨259, true, (242403/1000000)⟩, ⟨347, true, (2759/20000)⟩, ⟨567, true, (90803/500000)⟩, ⟨78, true, (96233/500000)⟩, ⟨256, true, (82789/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [22, 89, 39, 49, 32, 47, 69], ⟨278, true, (84903/500000)⟩⟩, ⟨.polynomial 82, [33, 89, 31, 50, 22, 90, 72], ⟨139, true, (158511/500000)⟩⟩, ⟨.polynomial 83, [38, 90, 96, 36, 37, 14, 80], ⟨479, true, (171089/1000000)⟩⟩, ⟨.polynomial 84, [36, 57, 107, 98, 35, 15, 62], ⟨279, true, (208349/1000000)⟩⟩, ⟨.polynomial 85, [29, 113, 11], ⟨25, true, (184593/500000)⟩⟩, ⟨.polynomial 86, [5, 115, 9], ⟨34, true, (255013/500000)⟩⟩, ⟨.polynomial 96, [92, 6, 103], ⟨57, false, (61651/125000)⟩⟩, ⟨.polynomial 38, [31, 22, 103], ⟨13, true, (389899/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (389899/1000000)⟩, ⟨57, false, (61651/125000)⟩, ⟨34, true, (255013/500000)⟩, ⟨25, true, (184593/500000)⟩, ⟨279, true, (208349/1000000)⟩, ⟨479, true, (171089/1000000)⟩, ⟨139, true, (158511/500000)⟩, ⟨278, true, (84903/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [119, 23, 24], ⟨14, true, (447889/1000000)⟩⟩, ⟨.polynomial 41, [119, 15, 56], ⟨48, true, (414959/1000000)⟩⟩, ⟨.polynomial 42, [119, 117, 15], ⟨57, true, (183803/500000)⟩⟩, ⟨.polynomial 44, [118, 25, 68], ⟨79, true, (46733/125000)⟩⟩, ⟨.polynomial 87, [18, 89, 100], ⟨79, false, (548317/1000000)⟩⟩, ⟨.polynomial 46, [22, 115, 109], ⟨123, true, (173407/500000)⟩⟩, ⟨.polynomial 97, [13, 10, 102], ⟨289, true, (94231/200000)⟩⟩, ⟨.polynomial 98, [112, 16, 106], ⟨135, true, (961/1600)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (961/1600)⟩, ⟨289, true, (94231/200000)⟩, ⟨123, true, (173407/500000)⟩, ⟨79, false, (548317/1000000)⟩, ⟨79, true, (46733/125000)⟩, ⟨57, true, (183803/500000)⟩, ⟨48, true, (414959/1000000)⟩, ⟨14, true, (447889/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 99, [113, 61, 21], ⟨356, true, (430791/1000000)⟩⟩, ⟨.polynomial 50, [114, 112, 29], ⟨359, true, (354361/1000000)⟩⟩, ⟨.polynomial 51, [76, 85, 107], ⟨138, false, (464771/1000000)⟩⟩, ⟨.polynomial 52, [24, 32, 69], ⟨568, true, (220307/500000)⟩⟩, ⟨.polynomial 56, [11, 102], ⟨15, true, (184711/1000000)⟩⟩, ⟨.polynomial 89, [39], ⟨135, false, (855229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [108, 119, 11, 22, 14, 0], ⟨137, false, (35807/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [108, 119, 38, 47, 29, 72, 112], ⟨678, true, (22563/200000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (22563/200000)⟩, ⟨137, false, (35807/100000)⟩, ⟨135, false, (855229/1000000)⟩, ⟨15, true, (184711/1000000)⟩, ⟨568, true, (220307/500000)⟩, ⟨138, false, (464771/1000000)⟩, ⟨359, true, (354361/1000000)⟩, ⟨356, true, (430791/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨678, true, (22563/200000)⟩, ⟨137, false, (35807/100000)⟩, ⟨135, false, (855229/1000000)⟩, ⟨15, true, (184711/1000000)⟩, ⟨568, true, (220307/500000)⟩, ⟨138, false, (464771/1000000)⟩, ⟨359, true, (354361/1000000)⟩, ⟨356, true, (430791/1000000)⟩, ⟨135, true, (961/1600)⟩, ⟨289, true, (94231/200000)⟩, ⟨123, true, (173407/500000)⟩, ⟨79, false, (548317/1000000)⟩, ⟨79, true, (46733/125000)⟩, ⟨57, true, (183803/500000)⟩, ⟨48, true, (414959/1000000)⟩, ⟨57, false, (61651/125000)⟩, ⟨34, true, (255013/500000)⟩, ⟨25, true, (184593/500000)⟩, ⟨279, true, (208349/1000000)⟩, ⟨479, true, (171089/1000000)⟩, ⟨139, true, (158511/500000)⟩, ⟨248, true, (185837/1000000)⟩, ⟨259, true, (242403/1000000)⟩, ⟨347, true, (2759/20000)⟩, ⟨567, true, (90803/500000)⟩, ⟨78, true, (96233/500000)⟩, ⟨256, true, (82789/500000)⟩, ⟨236, true, (80407/500000)⟩, ⟨358, true, (7263/62500)⟩, ⟨38, true, (151733/1000000)⟩, ⟨578, true, (37/250)⟩, ⟨69, true, (57941/500000)⟩, ⟨16, true, (20549/200000)⟩, ⟨146, true, (15759/62500)⟩, ⟨234, true, (177321/1000000)⟩, ⟨36, true, (97077/500000)⟩, ⟨189, true, (405793/1000000)⟩, ⟨468, true, (333501/1000000)⟩, ⟨389, true, (30417/100000)⟩, ⟨129, true, (31151/100000)⟩, ⟨246, true, (40121/125000)⟩, ⟨235, true, (176281/500000)⟩, ⟨45, true, (219107/500000)⟩, ⟨24, true, (177719/500000)⟩, ⟨124, true, (89923/125000)⟩, ⟨89, true, (355429/500000)⟩, ⟨58, true, (355429/500000)⟩, ⟨35, true, (151207/200000)⟩, ⟨367, true, (31237/200000)⟩, ⟨378, true, (11817/100000)⟩, ⟨456, true, (126107/500000)⟩, ⟨179, true, (219793/1000000)⟩, ⟨568, false, (2807/5000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 46, 48, 50, 51, 52, 54, 55, 57, 60, 62, 63, 64, 65, 66, 69, 73, 76, 78, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 85, 32, 35, 12, 84, 51], ⟨679, true, (177941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 86, 33, 36, 46, 39, 37], ⟨689, true, (10013/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [73, 52, 99, 101, 45, 19], ⟨26, true, (112109/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [74, 53, 100, 102, 19, 50], ⟨36, true, (48969/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [75, 54, 101, 103, 18, 50], ⟨68, true, (174179/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [20, 29, 100, 102, 77, 11, 89], ⟨369, false, (418821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [73, 10, 1, 103, 81, 34], ⟨356, false, (575049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 11, 2, 104, 103, 86, 43], ⟨169, true, (7993/62500)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (7993/62500)⟩, ⟨356, false, (575049/1000000)⟩, ⟨369, false, (418821/1000000)⟩, ⟨68, true, (174179/1000000)⟩, ⟨36, true, (48969/250000)⟩, ⟨26, true, (112109/1000000)⟩, ⟨689, true, (10013/25000)⟩, ⟨679, true, (177941/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 38, 33, 21, 104, 87, 44], ⟨179, true, (230907/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [20, 8, 40, 104, 38, 58, 47], ⟨368, true, (160609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 8, 41, 5, 52, 93, 92], ⟨456, true, (64707/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [76, 96, 101, 38, 45, 74], ⟨246, false, (244829/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [77, 97, 102, 39, 104, 20], ⟨156, true, (208347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 98, 103, 40, 35, 19, 92], ⟨569, true, (172719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 33, 32, 107, 108, 101, 52], ⟨378, true, (118497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 34, 99, 38, 25, 59, 54], ⟨127, true, (373131/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (373131/1000000)⟩, ⟨378, true, (118497/1000000)⟩, ⟨569, true, (172719/1000000)⟩, ⟨156, true, (208347/1000000)⟩, ⟨246, false, (244829/500000)⟩, ⟨456, true, (64707/250000)⟩, ⟨368, true, (160609/1000000)⟩, ⟨179, true, (230907/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [73, 35, 100, 39, 43, 56, 105], ⟨267, true, (138969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 36, 101, 40, 102, 50, 9], ⟨167, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 42, 66, 104, 105, 101, 55], ⟨478, true, (26379/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [74, 97, 49, 99, 60, 29, 113], ⟨237, true, (43237/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 98, 50, 100, 27, 105, 10], ⟨367, true, (159149/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [73, 21, 51, 45, 38, 18, 121], ⟨27, true, (174131/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [74, 22, 52, 46, 69, 18, 51], ⟨37, true, (142403/500000)⟩⟩, ⟨.polynomial 59, [118, 2], ⟨35, true, (758999/1000000)⟩⟩]
def state34 : List Endpoint := [⟨35, true, (758999/1000000)⟩, ⟨37, true, (142403/500000)⟩, ⟨27, true, (174131/1000000)⟩, ⟨367, true, (159149/1000000)⟩, ⟨237, true, (43237/250000)⟩, ⟨478, true, (26379/200000)⟩, ⟨167, true, (24097/200000)⟩, ⟨267, true, (138969/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨35, true, (758999/1000000)⟩, ⟨37, true, (142403/500000)⟩, ⟨27, true, (174131/1000000)⟩, ⟨367, true, (159149/1000000)⟩, ⟨237, true, (43237/250000)⟩, ⟨478, true, (26379/200000)⟩, ⟨167, true, (24097/200000)⟩, ⟨267, true, (138969/1000000)⟩, ⟨127, true, (373131/1000000)⟩, ⟨378, true, (118497/1000000)⟩, ⟨569, true, (172719/1000000)⟩, ⟨156, true, (208347/1000000)⟩, ⟨246, false, (244829/500000)⟩, ⟨456, true, (64707/250000)⟩, ⟨368, true, (160609/1000000)⟩, ⟨179, true, (230907/1000000)⟩, ⟨169, true, (7993/62500)⟩, ⟨356, false, (575049/1000000)⟩, ⟨369, false, (418821/1000000)⟩, ⟨26, true, (112109/1000000)⟩, ⟨689, true, (10013/25000)⟩, ⟨679, true, (177941/1000000)⟩, ⟨678, true, (22563/200000)⟩, ⟨137, false, (35807/100000)⟩, ⟨135, false, (855229/1000000)⟩, ⟨15, true, (184711/1000000)⟩, ⟨138, false, (464771/1000000)⟩, ⟨359, true, (354361/1000000)⟩, ⟨135, true, (961/1600)⟩, ⟨289, true, (94231/200000)⟩, ⟨123, true, (173407/500000)⟩, ⟨57, true, (183803/500000)⟩, ⟨139, true, (158511/500000)⟩, ⟨248, true, (185837/1000000)⟩, ⟨347, true, (2759/20000)⟩, ⟨78, true, (96233/500000)⟩, ⟨256, true, (82789/500000)⟩, ⟨358, true, (7263/62500)⟩, ⟨69, true, (57941/500000)⟩, ⟨146, true, (15759/62500)⟩, ⟨568, false, (2807/5000)⟩, ⟨236, false, (73299/250000)⟩, ⟨456, false, (415111/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨37, false, (201429075969/500000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (144142883749/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 37, 44, 45, 47, 49, 50, 52, 55, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [83, 22], ⟨58, true, (142533/200000)⟩⟩, ⟨.polynomial 61, [84, 23], ⟨89, true, (142533/200000)⟩⟩, ⟨.polynomial 62, [71, 8], ⟨124, true, (144067/200000)⟩⟩, ⟨.polynomial 0, [5, 89, 84], ⟨24, true, (360131/1000000)⟩⟩, ⟨.polynomial 90, [23, 89, 40], ⟨25, true, (370687/1000000)⟩⟩, ⟨.polynomial 91, [6, 91, 39], ⟨34, true, (128939/250000)⟩⟩, ⟨.polynomial 100, [69, 7, 80], ⟨57, false, (243739/500000)⟩⟩, ⟨.polynomial 1, [94, 92, 20], ⟨45, true, (111207/250000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (111207/250000)⟩, ⟨57, false, (243739/500000)⟩, ⟨34, true, (128939/250000)⟩, ⟨25, true, (370687/1000000)⟩, ⟨24, true, (360131/1000000)⟩, ⟨124, true, (144067/200000)⟩, ⟨89, true, (142533/200000)⟩, ⟨58, true, (142533/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [94, 43, 13], ⟨48, true, (417361/1000000)⟩⟩, ⟨.polynomial 64, [92, 47, 30], ⟨79, true, (386823/1000000)⟩⟩, ⟨.polynomial 65, [14, 89, 84], ⟨235, true, (89737/250000)⟩⟩, ⟨.polynomial 67, [92, 18, 80], ⟨246, true, (324969/1000000)⟩⟩, ⟨.polynomial 68, [90, 89, 28], ⟨129, true, (9809/31250)⟩⟩, ⟨.polynomial 70, [22, 85, 78], ⟨389, true, (304497/1000000)⟩⟩, ⟨.polynomial 71, [83, 19, 36], ⟨468, true, (33771/100000)⟩⟩, ⟨.polynomial 72, [81, 30, 80], ⟨189, true, (416907/1000000)⟩⟩]
def state36 : List Endpoint := [⟨189, true, (416907/1000000)⟩, ⟨468, true, (33771/100000)⟩, ⟨389, true, (304497/1000000)⟩, ⟨129, true, (9809/31250)⟩, ⟨246, true, (324969/1000000)⟩, ⟨235, true, (89737/250000)⟩, ⟨79, true, (386823/1000000)⟩, ⟨48, true, (417361/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 5, [12, 101, 11, 103, 75], ⟨26, true, (113067/1000000)⟩⟩, ⟨.polynomial 101, [17, 100, 18, 102, 10], ⟨36, true, (99567/500000)⟩⟩, ⟨.polynomial 7, [105, 17, 9, 103, 77], ⟨68, true, (17483/100000)⟩⟩, ⟨.polynomial 92, [49, 52, 101, 16, 68], ⟨234, true, (18789/100000)⟩⟩, ⟨.polynomial 11, [50, 6, 102, 52, 46], ⟨239, true, (72663/250000)⟩⟩, ⟨.polynomial 11, [51, 7, 103, 53, 73], ⟨138, true, (12073/50000)⟩⟩, ⟨.polynomial 73, [19, 91, 103, 61, 34], ⟨147, true, (184701/1000000)⟩⟩, ⟨.polynomial 93, [23, 94, 15, 60, 78], ⟨345, true, (4583/31250)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (4583/31250)⟩, ⟨147, true, (184701/1000000)⟩, ⟨138, true, (12073/50000)⟩, ⟨239, true, (72663/250000)⟩, ⟨234, true, (18789/100000)⟩, ⟨68, true, (17483/100000)⟩, ⟨36, true, (99567/500000)⟩, ⟨26, true, (113067/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [24, 91, 49, 51, 48], ⟨59, true, (15907/100000)⟩⟩, ⟨.polynomial 15, [22, 98, 103, 101, 78], ⟨146, true, (31541/125000)⟩⟩, ⟨.polynomial 20, [113, 37, 111, 0, 68], ⟨16, true, (103207/1000000)⟩⟩, ⟨.polynomial 75, [112, 47, 8, 37, 67], ⟨69, true, (15017/125000)⟩⟩, ⟨.polynomial 76, [59, 37, 63, 102, 89], ⟨578, true, (76279/500000)⟩⟩, ⟨.polynomial 21, [60, 101, 19, 103, 90], ⟨579, true, (2177/12500)⟩⟩, ⟨.polynomial 24, [118, 16, 28, 112, 77], ⟨38, true, (15203/100000)⟩⟩, ⟨.polynomial 25, [0, 102, 30, 106, 88], ⟨358, true, (116491/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (116491/1000000)⟩, ⟨38, true, (15203/100000)⟩, ⟨579, true, (2177/12500)⟩, ⟨578, true, (76279/500000)⟩, ⟨69, true, (15017/125000)⟩, ⟨16, true, (103207/1000000)⟩, ⟨146, true, (31541/125000)⟩, ⟨59, true, (15907/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [62, 119, 105, 28, 110, 26, 90], ⟨236, true, (82361/500000)⟩⟩, ⟨.polynomial 29, [99, 33, 42, 58, 11, 64, 88], ⟨137, true, (108683/500000)⟩⟩, ⟨.polynomial 77, [34, 111, 61, 17, 9, 1, 94], ⟨256, true, (42353/250000)⟩⟩, ⟨.polynomial 78, [118, 3, 57, 35, 16, 109, 52], ⟨78, true, (12251/62500)⟩⟩, ⟨.polynomial 32, [121, 2, 119, 64, 67, 109, 98], ⟨567, true, (184591/1000000)⟩⟩, ⟨.polynomial 79, [29, 46, 108, 38, 28, 111, 92], ⟨347, true, (70769/500000)⟩⟩, ⟨.polynomial 33, [118, 110, 105, 42, 25, 112, 61], ⟨259, true, (31159/125000)⟩⟩, ⟨.polynomial 102, [121, 55, 25, 117, 68, 112, 91], ⟨168, true, (150197/1000000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (150197/1000000)⟩, ⟨259, true, (31159/125000)⟩, ⟨347, true, (70769/500000)⟩, ⟨567, true, (184591/1000000)⟩, ⟨78, true, (12251/62500)⟩, ⟨256, true, (42353/250000)⟩, ⟨137, true, (108683/500000)⟩, ⟨236, true, (82361/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨168, true, (150197/1000000)⟩, ⟨259, true, (31159/125000)⟩, ⟨347, true, (70769/500000)⟩, ⟨567, true, (184591/1000000)⟩, ⟨78, true, (12251/62500)⟩, ⟨256, true, (42353/250000)⟩, ⟨236, true, (82361/500000)⟩, ⟨358, true, (116491/1000000)⟩, ⟨38, true, (15203/100000)⟩, ⟨579, true, (2177/12500)⟩, ⟨578, true, (76279/500000)⟩, ⟨69, true, (15017/125000)⟩, ⟨16, true, (103207/1000000)⟩, ⟨146, true, (31541/125000)⟩, ⟨345, true, (4583/31250)⟩, ⟨147, true, (184701/1000000)⟩, ⟨239, true, (72663/250000)⟩, ⟨234, true, (18789/100000)⟩, ⟨68, true, (17483/100000)⟩, ⟨36, true, (99567/500000)⟩, ⟨26, true, (113067/1000000)⟩, ⟨189, true, (416907/1000000)⟩, ⟨468, true, (33771/100000)⟩, ⟨389, true, (304497/1000000)⟩, ⟨129, true, (9809/31250)⟩, ⟨246, true, (324969/1000000)⟩, ⟨235, true, (89737/250000)⟩, ⟨79, true, (386823/1000000)⟩, ⟨48, true, (417361/1000000)⟩, ⟨45, true, (111207/250000)⟩, ⟨25, true, (370687/1000000)⟩, ⟨24, true, (360131/1000000)⟩, ⟨124, true, (144067/200000)⟩, ⟨89, true, (142533/200000)⟩, ⟨35, true, (758999/1000000)⟩, ⟨367, true, (159149/1000000)⟩, ⟨478, true, (26379/200000)⟩, ⟨127, true, (373131/1000000)⟩, ⟨378, true, (118497/1000000)⟩, ⟨456, true, (64707/250000)⟩, ⟨368, true, (160609/1000000)⟩, ⟨179, true, (230907/1000000)⟩, ⟨369, false, (418821/1000000)⟩, ⟨689, true, (10013/25000)⟩, ⟨679, true, (177941/1000000)⟩, ⟨678, true, (22563/200000)⟩, ⟨137, false, (35807/100000)⟩, ⟨123, true, (173407/500000)⟩, ⟨57, true, (183803/500000)⟩, ⟨568, false, (2807/5000)⟩, ⟨236, false, (73299/250000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨134, false, (107067/125000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 40, 43, 45, 48, 49, 53, 54, 55, 58, 60, 61, 62, 63, 70, 71, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [17, 73, 82, 37, 89, 15, 46], ⟨248, true, (193683/1000000)⟩⟩, ⟨.polynomial 94, [90, 42, 24, 38, 17, 74, 56], ⟨137, true, (55931/250000)⟩⟩, ⟨.polynomial 95, [36, 47, 83, 20, 50, 42, 51], ⟨37, true, (71663/250000)⟩⟩, ⟨.polynomial 103, [98, 46, 92, 14, 11, 87, 45], ⟨28, true, (149371/1000000)⟩⟩, ⟨.polynomial 81, [21, 77, 36, 42, 51, 40, 58], ⟨278, true, (173459/1000000)⟩⟩, ⟨.polynomial 82, [52, 77, 29, 43, 21, 78, 61], ⟨139, true, (5113/15625)⟩⟩, ⟨.polynomial 104, [101, 15, 32, 33, 36, 85, 76], ⟨279, true, (109513/500000)⟩⟩, ⟨.polynomial 83, [36, 79, 85, 34, 35, 16, 70], ⟨479, true, (8997/50000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (8997/50000)⟩, ⟨279, true, (109513/500000)⟩, ⟨139, true, (5113/15625)⟩, ⟨278, true, (173459/1000000)⟩, ⟨28, true, (149371/1000000)⟩, ⟨37, true, (71663/250000)⟩, ⟨137, true, (55931/250000)⟩, ⟨248, true, (193683/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 85, [28, 100, 13], ⟨25, true, (375479/1000000)⟩⟩, ⟨.polynomial 38, [28, 21, 89], ⟨13, true, (395341/1000000)⟩⟩, ⟨.polynomial 41, [103, 14, 46], ⟨48, true, (420911/1000000)⟩⟩, ⟨.polynomial 42, [103, 101, 14], ⟨57, true, (370591/1000000)⟩⟩, ⟨.polynomial 105, [75, 16, 22], ⟨57, false, (485209/1000000)⟩⟩, ⟨.polynomial 105, [1, 17, 23], ⟨58, true, (143833/200000)⟩⟩, ⟨.polynomial 44, [104, 25, 58], ⟨79, true, (391077/1000000)⟩⟩, ⟨.polynomial 87, [19, 77, 87], ⟨79, false, (544767/1000000)⟩⟩]
def state41 : List Endpoint := [⟨79, false, (544767/1000000)⟩, ⟨79, true, (391077/1000000)⟩, ⟨58, true, (143833/200000)⟩, ⟨57, false, (485209/1000000)⟩, ⟨57, true, (370591/1000000)⟩, ⟨48, true, (420911/1000000)⟩, ⟨13, true, (395341/1000000)⟩, ⟨25, true, (375479/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [22, 101, 96], ⟨123, true, (175361/500000)⟩⟩, ⟨.polynomial 106, [76, 42, 102], ⟨146, false, (438567/1000000)⟩⟩, ⟨.polynomial 97, [13, 11, 90], ⟨289, true, (97097/200000)⟩⟩, ⟨.polynomial 98, [100, 17, 94], ⟨135, true, (607207/1000000)⟩⟩, ⟨.polynomial 99, [101, 55, 23], ⟨356, true, (21837/50000)⟩⟩, ⟨.polynomial 50, [102, 100, 30], ⟨359, true, (2251/6250)⟩⟩, ⟨.polynomial 51, [68, 74, 95], ⟨138, false, (457987/1000000)⟩⟩, ⟨.polynomial 52, [26, 33, 68], ⟨568, true, (112491/250000)⟩⟩]
def state42 : List Endpoint := [⟨568, true, (112491/250000)⟩, ⟨138, false, (457987/1000000)⟩, ⟨359, true, (2251/6250)⟩, ⟨356, true, (21837/50000)⟩, ⟨135, true, (607207/1000000)⟩, ⟨289, true, (97097/200000)⟩, ⟨146, false, (438567/1000000)⟩, ⟨123, true, (175361/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 107, [63, 6], ⟨145, true, (73933/500000)⟩⟩, ⟨.polynomial 108, [0], ⟨134, false, (426067/500000)⟩⟩, ⟨.polynomial 89, [40], ⟨135, false, (26667/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [97, 108, 15, 24, 97], ⟨37, false, (401693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [98, 109, 16, 25, 18, 1], ⟨137, false, (17683/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [98, 109, 41, 48, 14, 108, 70], ⟨679, true, (23173/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 110, 42, 49, 63, 53, 51], ⟨689, true, (405521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [98, 70, 123, 125, 62, 22], ⟨26, true, (7113/62500)⟩⟩]
def state43 : List Endpoint := [⟨26, true, (7113/62500)⟩, ⟨689, true, (405521/1000000)⟩, ⟨679, true, (23173/125000)⟩, ⟨137, false, (17683/50000)⟩, ⟨37, false, (401693/1000000)⟩, ⟨135, false, (26667/31250)⟩, ⟨134, false, (426067/500000)⟩, ⟨145, true, (73933/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [99, 71, 124, 126, 21, 18], ⟨68, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [20, 36, 123, 125, 67, 30], ⟨36, true, (200419/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [21, 37, 124, 126, 102, 12, 113], ⟨369, false, (12853/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [98, 11, 2, 127, 105, 42], ⟨356, false, (572729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [99, 12, 3, 128, 127, 110, 57], ⟨169, true, (16141/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [100, 47, 41, 25, 128, 111, 58], ⟨179, true, (118483/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [22, 8, 49, 128, 46, 76, 61], ⟨368, true, (161661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [101, 8, 50, 6, 68, 117, 116], ⟨456, true, (66029/250000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (66029/250000)⟩, ⟨368, true, (161661/1000000)⟩, ⟨179, true, (118483/500000)⟩, ⟨169, true, (16141/125000)⟩, ⟨356, false, (572729/1000000)⟩, ⟨369, false, (12853/31250)⟩, ⟨36, true, (200419/1000000)⟩, ⟨68, true, (35277/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (66029/250000)⟩, ⟨368, true, (161661/1000000)⟩, ⟨179, true, (118483/500000)⟩, ⟨169, true, (16141/125000)⟩, ⟨356, false, (572729/1000000)⟩, ⟨369, false, (12853/31250)⟩, ⟨36, true, (200419/1000000)⟩, ⟨68, true, (35277/200000)⟩, ⟨26, true, (7113/62500)⟩, ⟨689, true, (405521/1000000)⟩, ⟨679, true, (23173/125000)⟩, ⟨137, false, (17683/50000)⟩, ⟨37, false, (401693/1000000)⟩, ⟨134, false, (426067/500000)⟩, ⟨568, true, (112491/250000)⟩, ⟨138, false, (457987/1000000)⟩, ⟨359, true, (2251/6250)⟩, ⟨356, true, (21837/50000)⟩, ⟨135, true, (607207/1000000)⟩, ⟨289, true, (97097/200000)⟩, ⟨123, true, (175361/500000)⟩, ⟨57, true, (370591/1000000)⟩, ⟨25, true, (375479/1000000)⟩, ⟨479, true, (8997/50000)⟩, ⟨279, true, (109513/500000)⟩, ⟨139, true, (5113/15625)⟩, ⟨278, true, (173459/1000000)⟩, ⟨28, true, (149371/1000000)⟩, ⟨137, true, (55931/250000)⟩, ⟨248, true, (193683/1000000)⟩, ⟨168, true, (150197/1000000)⟩, ⟨259, true, (31159/125000)⟩, ⟨347, true, (70769/500000)⟩, ⟨567, true, (184591/1000000)⟩, ⟨78, true, (12251/62500)⟩, ⟨256, true, (42353/250000)⟩, ⟨236, true, (82361/500000)⟩, ⟨38, true, (15203/100000)⟩, ⟨578, true, (76279/500000)⟩, ⟨69, true, (15017/125000)⟩, ⟨16, true, (103207/1000000)⟩, ⟨146, true, (31541/125000)⟩, ⟨345, true, (4583/31250)⟩, ⟨468, true, (33771/100000)⟩, ⟨389, true, (304497/1000000)⟩, ⟨129, true, (9809/31250)⟩, ⟨246, true, (324969/1000000)⟩, ⟨235, true, (89737/250000)⟩, ⟨124, true, (144067/200000)⟩, ⟨35, true, (758999/1000000)⟩, ⟨367, true, (159149/1000000)⟩, ⟨378, true, (118497/1000000)⟩, ⟨568, false, (2807/5000)⟩, ⟨236, false, (73299/250000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (23238664521/80000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 28, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 62, 63, 64, 65, 66, 72, 74, 75, 78, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [63, 82, 87, 36, 89, 18], ⟨156, true, (26203/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 88, 37, 32, 17, 77], ⟨569, true, (175177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 84, 89, 38, 28, 53, 77], ⟨678, true, (113563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 26, 27, 93, 94, 87, 47], ⟨378, true, (118537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 27, 85, 36, 24, 52, 49], ⟨127, true, (376147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [61, 28, 86, 37, 41, 51, 91], ⟨267, true, (141317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 29, 87, 38, 88, 47, 9], ⟨167, true, (12093/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 40, 57, 90, 91, 87, 50], ⟨478, true, (2074/15625)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (2074/15625)⟩, ⟨167, true, (12093/100000)⟩, ⟨267, true, (141317/1000000)⟩, ⟨127, true, (376147/1000000)⟩, ⟨378, true, (118537/1000000)⟩, ⟨678, true, (113563/1000000)⟩, ⟨569, true, (175177/1000000)⟩, ⟨156, true, (26203/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 83, 46, 85, 55, 28, 99], ⟨237, true, (175989/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 84, 47, 86, 26, 91, 10], ⟨367, true, (80131/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [62, 7, 48, 43, 32, 18, 37], ⟨27, true, (178433/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 8, 49, 44, 60, 17, 48], ⟨37, true, (7199/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [64, 9, 50, 45, 64], ⟨567, false, (295279/1000000)⟩⟩, ⟨.polynomial 59, [105, 3], ⟨35, true, (47507/62500)⟩⟩, ⟨.polynomial 61, [106, 11], ⟨89, true, (713413/1000000)⟩⟩, ⟨.polynomial 62, [93, 8], ⟨124, true, (36039/50000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (36039/50000)⟩, ⟨89, true, (713413/1000000)⟩, ⟨35, true, (47507/62500)⟩, ⟨567, false, (295279/1000000)⟩, ⟨37, true, (7199/25000)⟩, ⟨27, true, (178433/1000000)⟩, ⟨367, true, (80131/500000)⟩, ⟨237, true, (175989/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [5, 111, 106], ⟨24, true, (364433/1000000)⟩⟩, ⟨.polynomial 90, [25, 111, 52], ⟨25, true, (18811/50000)⟩⟩, ⟨.polynomial 91, [6, 113, 50], ⟨34, true, (261249/500000)⟩⟩, ⟨.polynomial 109, [91, 25, 113], ⟨356, false, (114373/200000)⟩⟩, ⟨.polynomial 100, [92, 8, 103], ⟨57, false, (121081/250000)⟩⟩, ⟨.polynomial 1, [117, 115, 21], ⟨45, true, (112529/250000)⟩⟩, ⟨.polynomial 63, [117, 56, 14], ⟨48, true, (52719/125000)⟩⟩, ⟨.polynomial 110, [117, 30, 37], ⟨58, true, (719349/1000000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (719349/1000000)⟩, ⟨48, true, (52719/125000)⟩, ⟨45, true, (112529/250000)⟩, ⟨57, false, (121081/250000)⟩, ⟨356, false, (114373/200000)⟩, ⟨34, true, (261249/500000)⟩, ⟨25, true, (18811/50000)⟩, ⟨24, true, (364433/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 111, [64, 31, 54], ⟨18, true, (429789/1000000)⟩⟩, ⟨.polynomial 64, [117, 64, 35], ⟨79, true, (9963/25000)⟩⟩, ⟨.polynomial 65, [17, 114, 109], ⟨235, true, (361989/1000000)⟩⟩, ⟨.polynomial 67, [117, 21, 105], ⟨246, true, (327317/1000000)⟩⟩, ⟨.polynomial 68, [115, 114, 31], ⟨129, true, (39391/125000)⟩⟩, ⟨.polynomial 70, [25, 110, 103], ⟨389, true, (304537/1000000)⟩⟩, ⟨.polynomial 71, [108, 22, 27], ⟨468, true, (339299/1000000)⟩⟩, ⟨.polynomial 112, [64, 69, 28], ⟨568, true, (56339/125000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (56339/125000)⟩, ⟨468, true, (339299/1000000)⟩, ⟨389, true, (304537/1000000)⟩, ⟨129, true, (39391/125000)⟩, ⟨246, true, (327317/1000000)⟩, ⟨235, true, (361989/1000000)⟩, ⟨79, true, (9963/25000)⟩, ⟨18, true, (429789/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨568, true, (56339/125000)⟩, ⟨468, true, (339299/1000000)⟩, ⟨389, true, (304537/1000000)⟩, ⟨129, true, (39391/125000)⟩, ⟨246, true, (327317/1000000)⟩, ⟨235, true, (361989/1000000)⟩, ⟨79, true, (9963/25000)⟩, ⟨18, true, (429789/1000000)⟩, ⟨58, true, (719349/1000000)⟩, ⟨48, true, (52719/125000)⟩, ⟨45, true, (112529/250000)⟩, ⟨57, false, (121081/250000)⟩, ⟨356, false, (114373/200000)⟩, ⟨34, true, (261249/500000)⟩, ⟨25, true, (18811/50000)⟩, ⟨24, true, (364433/1000000)⟩, ⟨124, true, (36039/50000)⟩, ⟨89, true, (713413/1000000)⟩, ⟨35, true, (47507/62500)⟩, ⟨567, false, (295279/1000000)⟩, ⟨37, true, (7199/25000)⟩, ⟨367, true, (80131/500000)⟩, ⟨237, true, (175989/1000000)⟩, ⟨478, true, (2074/15625)⟩, ⟨167, true, (12093/100000)⟩, ⟨127, true, (376147/1000000)⟩, ⟨378, true, (118537/1000000)⟩, ⟨678, true, (113563/1000000)⟩, ⟨569, true, (175177/1000000)⟩, ⟨156, true, (26203/125000)⟩, ⟨456, true, (66029/250000)⟩, ⟨368, true, (161661/1000000)⟩, ⟨179, true, (118483/500000)⟩, ⟨169, true, (16141/125000)⟩, ⟨369, false, (12853/31250)⟩, ⟨689, true, (405521/1000000)⟩, ⟨679, true, (23173/125000)⟩, ⟨137, false, (17683/50000)⟩, ⟨37, false, (401693/1000000)⟩, ⟨134, false, (426067/500000)⟩, ⟨138, false, (457987/1000000)⟩, ⟨135, true, (607207/1000000)⟩, ⟨289, true, (97097/200000)⟩, ⟨123, true, (175361/500000)⟩, ⟨57, true, (370591/1000000)⟩, ⟨139, true, (5113/15625)⟩, ⟨28, true, (149371/1000000)⟩, ⟨137, true, (55931/250000)⟩, ⟨248, true, (193683/1000000)⟩, ⟨259, true, (31159/125000)⟩, ⟨78, true, (12251/62500)⟩, ⟨38, true, (15203/100000)⟩, ⟨345, true, (4583/31250)⟩, ⟨568, false, (2807/5000)⟩, ⟨236, false, (73299/250000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨34, false, (99717467583/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (118228906347/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 41, 42, 43, 44, 45, 47, 50, 51, 52, 53, 57, 59, 60, 61, 63, 66, 69, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [76, 32, 75], ⟨189, true, (211483/500000)⟩⟩, ⟨.polynomial 5, [16, 95, 15, 97, 71], ⟨26, true, (114589/1000000)⟩⟩, ⟨.polynomial 101, [20, 94, 22, 96, 13], ⟨36, true, (201251/1000000)⟩⟩, ⟨.polynomial 92, [46, 51, 94, 19, 63], ⟨234, true, (192921/1000000)⟩⟩, ⟨.polynomial 9, [22, 88, 55, 56, 78], ⟨358, true, (58281/500000)⟩⟩, ⟨.polynomial 11, [48, 7, 96, 50, 45], ⟨239, true, (14983/50000)⟩⟩, ⟨.polynomial 93, [24, 86, 16, 1, 72], ⟨345, true, (36927/250000)⟩⟩, ⟨.polynomial 15, [23, 89, 94, 92, 71], ⟨146, true, (50483/200000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (50483/200000)⟩, ⟨345, true, (36927/250000)⟩, ⟨239, true, (14983/50000)⟩, ⟨358, true, (58281/500000)⟩, ⟨234, true, (192921/1000000)⟩, ⟨36, true, (201251/1000000)⟩, ⟨26, true, (114589/1000000)⟩, ⟨189, true, (211483/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 113, [102, 32, 100, 37, 27], ⟨16, true, (10411/100000)⟩⟩, ⟨.polynomial 114, [103, 36, 101, 9, 28], ⟨68, true, (88861/500000)⟩⟩, ⟨.polynomial 75, [104, 45, 0, 38, 63], ⟨69, true, (122633/1000000)⟩⟩, ⟨.polynomial 76, [55, 37, 61, 94, 49], ⟨578, true, (7737/50000)⟩⟩, ⟨.polynomial 21, [56, 93, 18, 95, 50], ⟨579, true, (11129/62500)⟩⟩, ⟨.polynomial 24, [59, 15, 30, 104, 71], ⟨38, true, (154331/1000000)⟩⟩, ⟨.polynomial 25, [0, 94, 22, 98, 82], ⟨358, true, (58851/500000)⟩⟩, ⟨.polynomial 28, [58, 111, 97, 30, 102, 28, 84], ⟨236, true, (166737/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (166737/1000000)⟩, ⟨358, true, (58851/500000)⟩, ⟨38, true, (154331/1000000)⟩, ⟨579, true, (11129/62500)⟩, ⟨578, true, (7737/50000)⟩, ⟨69, true, (122633/1000000)⟩, ⟨68, true, (88861/500000)⟩, ⟨16, true, (10411/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 115, [44, 31, 102, 26, 65, 112, 83], ⟨256, true, (172861/1000000)⟩⟩, ⟨.polynomial 78, [109, 2, 44, 35, 7, 100, 29], ⟨78, true, (198989/1000000)⟩⟩, ⟨.polynomial 32, [112, 65, 110, 59, 62, 100, 90], ⟨567, true, (18707/100000)⟩⟩, ⟨.polynomial 79, [29, 45, 99, 39, 28, 102, 85], ⟨347, true, (143153/1000000)⟩⟩, ⟨.polynomial 33, [109, 101, 97, 42, 23, 103, 57], ⟨259, true, (126753/500000)⟩⟩, ⟨.polynomial 116, [64, 99, 103, 111, 108, 1, 75], ⟨147, true, (186153/1000000)⟩⟩, ⟨.polynomial 117, [29, 9, 21, 66, 115, 10, 87], ⟨157, true, (297041/1000000)⟩⟩, ⟨.polynomial 102, [114, 56, 25, 110, 65, 105, 86], ⟨168, true, (19099/125000)⟩⟩]
def state51 : List Endpoint := [⟨168, true, (19099/125000)⟩, ⟨157, true, (297041/1000000)⟩, ⟨147, true, (186153/1000000)⟩, ⟨259, true, (126753/500000)⟩, ⟨347, true, (143153/1000000)⟩, ⟨567, true, (18707/100000)⟩, ⟨78, true, (198989/1000000)⟩, ⟨256, true, (172861/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [20, 100, 108, 49, 115, 2, 61], ⟨248, true, (49649/250000)⟩⟩, ⟨.polynomial 94, [116, 57, 27, 50, 19, 101, 83], ⟨137, true, (113473/500000)⟩⟩, ⟨.polynomial 95, [44, 53, 109, 16, 70, 57, 79], ⟨37, true, (72479/250000)⟩⟩, ⟨.polynomial 103, [124, 62, 118, 16, 13, 113, 61], ⟨28, true, (154319/1000000)⟩⟩, ⟨.polynomial 81, [24, 104, 44, 54, 71, 51, 67], ⟨278, true, (175951/1000000)⟩⟩, ⟨.polynomial 82, [72, 104, 32, 55, 23, 105, 88], ⟨139, true, (331847/1000000)⟩⟩, ⟨.polynomial 104, [127, 17, 35, 36, 44, 111, 103], ⟨279, true, (226293/1000000)⟩⟩, ⟨.polynomial 83, [41, 106, 111, 37, 40, 18, 97], ⟨479, true, (92363/500000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (92363/500000)⟩, ⟨279, true, (226293/1000000)⟩, ⟨139, true, (331847/1000000)⟩, ⟨278, true, (175951/1000000)⟩, ⟨28, true, (154319/1000000)⟩, ⟨37, true, (72479/250000)⟩, ⟨137, true, (113473/500000)⟩, ⟨248, true, (49649/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨479, true, (92363/500000)⟩, ⟨279, true, (226293/1000000)⟩, ⟨139, true, (331847/1000000)⟩, ⟨278, true, (175951/1000000)⟩, ⟨28, true, (154319/1000000)⟩, ⟨37, true, (72479/250000)⟩, ⟨137, true, (113473/500000)⟩, ⟨248, true, (49649/250000)⟩, ⟨168, true, (19099/125000)⟩, ⟨157, true, (297041/1000000)⟩, ⟨259, true, (126753/500000)⟩, ⟨347, true, (143153/1000000)⟩, ⟨567, true, (18707/100000)⟩, ⟨78, true, (198989/1000000)⟩, ⟨256, true, (172861/1000000)⟩, ⟨236, true, (166737/1000000)⟩, ⟨358, true, (58851/500000)⟩, ⟨38, true, (154331/1000000)⟩, ⟨579, true, (11129/62500)⟩, ⟨578, true, (7737/50000)⟩, ⟨69, true, (122633/1000000)⟩, ⟨16, true, (10411/100000)⟩, ⟨146, true, (50483/200000)⟩, ⟨345, true, (36927/250000)⟩, ⟨36, true, (201251/1000000)⟩, ⟨26, true, (114589/1000000)⟩, ⟨189, true, (211483/500000)⟩, ⟨468, true, (339299/1000000)⟩, ⟨389, true, (304537/1000000)⟩, ⟨129, true, (39391/125000)⟩, ⟨246, true, (327317/1000000)⟩, ⟨235, true, (361989/1000000)⟩, ⟨45, true, (112529/250000)⟩, ⟨24, true, (364433/1000000)⟩, ⟨124, true, (36039/50000)⟩, ⟨89, true, (713413/1000000)⟩, ⟨35, true, (47507/62500)⟩, ⟨367, true, (80131/500000)⟩, ⟨378, true, (118537/1000000)⟩, ⟨678, true, (113563/1000000)⟩, ⟨156, true, (26203/125000)⟩, ⟨456, true, (66029/250000)⟩, ⟨179, true, (118483/500000)⟩, ⟨679, true, (23173/125000)⟩, ⟨137, false, (17683/50000)⟩, ⟨568, false, (2807/5000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨124, false, (107067/125000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 29, 30, 31, 33, 34, 35, 36, 37, 42, 47, 48, 49, 50, 53, 58, 59, 61, 62, 64, 68, 69, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 85, [25, 83, 14], ⟨25, true, (7609/20000)⟩⟩, ⟨.polynomial 38, [25, 22, 73], ⟨13, true, (398361/1000000)⟩⟩, ⟨.polynomial 42, [85, 83, 14], ⟨57, true, (37307/100000)⟩⟩, ⟨.polynomial 105, [60, 16, 22], ⟨57, false, (240027/500000)⟩⟩, ⟨.polynomial 105, [1, 17, 23], ⟨58, true, (726799/1000000)⟩⟩, ⟨.polynomial 44, [86, 25, 48], ⟨79, true, (401017/1000000)⟩⟩, ⟨.polynomial 87, [19, 62, 71], ⟨79, false, (270897/500000)⟩⟩, ⟨.polynomial 46, [22, 84, 79], ⟨123, true, (352737/1000000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (352737/1000000)⟩, ⟨79, false, (270897/500000)⟩, ⟨79, true, (401017/1000000)⟩, ⟨58, true, (726799/1000000)⟩, ⟨57, false, (240027/500000)⟩, ⟨57, true, (37307/100000)⟩, ⟨13, true, (398361/1000000)⟩, ⟨25, true, (7609/20000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 106, [61, 38, 85], ⟨146, false, (436219/1000000)⟩⟩, ⟨.polynomial 118, [23, 86, 49], ⟨125, true, (95097/200000)⟩⟩, ⟨.polynomial 97, [13, 11, 75], ⟨289, true, (123811/250000)⟩⟩, ⟨.polynomial 98, [84, 17, 20], ⟨135, true, (616987/1000000)⟩⟩, ⟨.polynomial 99, [85, 49, 24], ⟨356, true, (110083/250000)⟩⟩, ⟨.polynomial 50, [86, 84, 31], ⟨359, true, (11377/31250)⟩⟩, ⟨.polynomial 51, [58, 61, 80], ⟨138, false, (453577/1000000)⟩⟩, ⟨.polynomial 52, [27, 60, 54], ⟨578, false, (260767/1000000)⟩⟩]
def state54 : List Endpoint := [⟨578, false, (260767/1000000)⟩, ⟨138, false, (453577/1000000)⟩, ⟨359, true, (11377/31250)⟩, ⟨356, true, (110083/250000)⟩, ⟨135, true, (616987/1000000)⟩, ⟨289, true, (123811/250000)⟩, ⟨125, true, (95097/200000)⟩, ⟨146, false, (436219/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [28, 35, 55], ⟨568, true, (455373/1000000)⟩⟩, ⟨.polynomial 107, [58, 8], ⟨145, true, (151493/1000000)⟩⟩, ⟨.polynomial 108, [0], ⟨134, false, (848507/1000000)⟩⟩, ⟨.polynomial 89, [42], ⟨135, false, (213073/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [84, 93, 17, 25, 84], ⟨37, false, (199607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [85, 94, 18, 26, 85], ⟨357, false, (101149/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [86, 95, 19, 27, 20, 2], ⟨137, false, (70081/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 95, 44, 47, 17, 94, 65], ⟨679, true, (94731/500000)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (94731/500000)⟩, ⟨137, false, (70081/200000)⟩, ⟨357, false, (101149/500000)⟩, ⟨37, false, (199607/500000)⟩, ⟨135, false, (213073/250000)⟩, ⟨134, false, (848507/1000000)⟩, ⟨145, true, (151493/1000000)⟩, ⟨568, true, (455373/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 96, 45, 48, 59, 52, 50], ⟨689, true, (204049/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [86, 66, 108, 110, 58, 24], ⟨26, true, (115243/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [22, 38, 107, 109, 62, 31], ⟨36, true, (10171/50000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [23, 39, 108, 110, 22, 40], ⟨68, true, (179351/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [24, 40, 109, 111, 92, 6], ⟨356, false, (113843/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [25, 41, 110, 112, 91, 15, 100], ⟨369, false, (203141/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [26, 42, 111, 113, 87, 14], ⟨568, false, (561247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 14, 3, 114, 113, 98, 57], ⟨169, true, (32451/250000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (32451/250000)⟩, ⟨568, false, (561247/1000000)⟩, ⟨369, false, (203141/500000)⟩, ⟨356, false, (113843/200000)⟩, ⟨68, true, (179351/1000000)⟩, ⟨36, true, (10171/50000)⟩, ⟨26, true, (115243/1000000)⟩, ⟨689, true, (204049/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [89, 51, 45, 29, 114, 99, 58], ⟨179, true, (752/3125)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [26, 9, 53, 114, 50, 71, 61], ⟨368, true, (162981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [90, 9, 54, 6, 66, 104, 103], ⟨456, true, (267791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [90, 107, 112, 50, 25, 23], ⟨156, true, (212021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [91, 108, 113, 51, 46, 22, 103], ⟨569, true, (44189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [92, 109, 114, 52, 40, 75, 103], ⟨678, true, (57027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [90, 38, 39, 117, 118, 112, 66], ⟨378, true, (118541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [87, 39, 110, 50, 31, 73, 68], ⟨127, true, (377731/1000000)⟩⟩]
def state57 : List Endpoint := [⟨127, true, (377731/1000000)⟩, ⟨378, true, (118541/1000000)⟩, ⟨678, true, (57027/500000)⟩, ⟨569, true, (44189/250000)⟩, ⟨156, true, (212021/1000000)⟩, ⟨456, true, (267791/1000000)⟩, ⟨368, true, (162981/1000000)⟩, ⟨179, true, (752/3125)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨127, true, (377731/1000000)⟩, ⟨378, true, (118541/1000000)⟩, ⟨678, true, (57027/500000)⟩, ⟨569, true, (44189/250000)⟩, ⟨156, true, (212021/1000000)⟩, ⟨456, true, (267791/1000000)⟩, ⟨368, true, (162981/1000000)⟩, ⟨179, true, (752/3125)⟩, ⟨169, true, (32451/250000)⟩, ⟨568, false, (561247/1000000)⟩, ⟨369, false, (203141/500000)⟩, ⟨356, false, (113843/200000)⟩, ⟨68, true, (179351/1000000)⟩, ⟨36, true, (10171/50000)⟩, ⟨26, true, (115243/1000000)⟩, ⟨689, true, (204049/500000)⟩, ⟨679, true, (94731/500000)⟩, ⟨137, false, (70081/200000)⟩, ⟨37, false, (199607/500000)⟩, ⟨134, false, (848507/1000000)⟩, ⟨568, true, (455373/1000000)⟩, ⟨138, false, (453577/1000000)⟩, ⟨356, true, (110083/250000)⟩, ⟨135, true, (616987/1000000)⟩, ⟨289, true, (123811/250000)⟩, ⟨123, true, (352737/1000000)⟩, ⟨57, false, (240027/500000)⟩, ⟨57, true, (37307/100000)⟩, ⟨25, true, (7609/20000)⟩, ⟨479, true, (92363/500000)⟩, ⟨139, true, (331847/1000000)⟩, ⟨28, true, (154319/1000000)⟩, ⟨137, true, (113473/500000)⟩, ⟨248, true, (49649/250000)⟩, ⟨168, true, (19099/125000)⟩, ⟨157, true, (297041/1000000)⟩, ⟨259, true, (126753/500000)⟩, ⟨347, true, (143153/1000000)⟩, ⟨567, true, (18707/100000)⟩, ⟨78, true, (198989/1000000)⟩, ⟨256, true, (172861/1000000)⟩, ⟨358, true, (58851/500000)⟩, ⟨38, true, (154331/1000000)⟩, ⟨578, true, (7737/50000)⟩, ⟨69, true, (122633/1000000)⟩, ⟨16, true, (10411/100000)⟩, ⟨146, true, (50483/200000)⟩, ⟨468, true, (339299/1000000)⟩, ⟨235, true, (361989/1000000)⟩, ⟨35, true, (47507/62500)⟩, ⟨367, true, (80131/500000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 28, 29, 32, 36, 37, 39, 40, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 67, 71, 76, 77, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 29, 75, 37, 76, 46, 8], ⟨167, true, (121159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 39, 51, 78, 79, 75, 48], ⟨478, true, (133241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [53, 72, 45, 37, 50, 27, 86], ⟨237, true, (11093/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 73, 46, 38, 25, 79, 9], ⟨367, true, (80893/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [13, 6, 47, 42, 32, 18, 35], ⟨27, true, (182161/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [14, 7, 48, 43, 54, 18, 47], ⟨37, true, (290969/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [15, 8, 49, 44, 15], ⟨567, false, (292453/1000000)⟩⟩, ⟨.polynomial 59, [92, 3], ⟨35, true, (190409/250000)⟩⟩]
def state58 : List Endpoint := [⟨35, true, (190409/250000)⟩, ⟨567, false, (292453/1000000)⟩, ⟨37, true, (290969/1000000)⟩, ⟨27, true, (182161/1000000)⟩, ⟨367, true, (80893/500000)⟩, ⟨237, true, (11093/62500)⟩, ⟨478, true, (133241/1000000)⟩, ⟨167, true, (121159/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [93, 10], ⟨89, true, (44619/62500)⟩⟩, ⟨.polynomial 62, [81, 8], ⟨124, true, (721009/1000000)⟩⟩, ⟨.polynomial 0, [5, 98, 93], ⟨24, true, (368161/1000000)⟩⟩, ⟨.polynomial 90, [25, 98, 51], ⟨25, true, (23819/62500)⟩⟩, ⟨.polynomial 91, [6, 100, 49], ⟨34, true, (263561/500000)⟩⟩, ⟨.polynomial 109, [81, 26, 100], ⟨356, false, (17777/31250)⟩⟩, ⟨.polynomial 1, [103, 101, 19], ⟨45, true, (453791/1000000)⟩⟩, ⟨.polynomial 63, [103, 54, 13], ⟨48, true, (42523/100000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (42523/100000)⟩, ⟨45, true, (453791/1000000)⟩, ⟨356, false, (17777/31250)⟩, ⟨34, true, (263561/500000)⟩, ⟨25, true, (23819/62500)⟩, ⟨24, true, (368161/1000000)⟩, ⟨124, true, (721009/1000000)⟩, ⟨89, true, (44619/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 110, [103, 28, 36], ⟨58, true, (181931/250000)⟩⟩, ⟨.polynomial 111, [62, 29, 51], ⟨18, true, (436253/1000000)⟩⟩, ⟨.polynomial 64, [103, 62, 34], ⟨79, true, (81019/200000)⟩⟩, ⟨.polynomial 65, [16, 101, 96], ⟨235, true, (11359/31250)⟩⟩, ⟨.polynomial 119, [60, 101, 24], ⟨125, true, (238941/500000)⟩⟩, ⟨.polynomial 68, [102, 101, 29], ⟨129, true, (78951/250000)⟩⟩, ⟨.polynomial 70, [23, 97, 91], ⟨389, true, (304541/1000000)⟩⟩, ⟨.polynomial 71, [95, 21, 25], ⟨468, true, (68059/200000)⟩⟩]
def state60 : List Endpoint := [⟨468, true, (68059/200000)⟩, ⟨389, true, (304541/1000000)⟩, ⟨129, true, (78951/250000)⟩, ⟨125, true, (238941/500000)⟩, ⟨235, true, (11359/31250)⟩, ⟨79, true, (81019/200000)⟩, ⟨18, true, (436253/1000000)⟩, ⟨58, true, (181931/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 112, [62, 67, 26], ⟨568, true, (56983/125000)⟩⟩, ⟨.polynomial 72, [95, 32, 94], ⟨189, true, (5333/12500)⟩⟩, ⟨.polynomial 5, [15, 113, 14, 115, 91], ⟨26, true, (115921/1000000)⟩⟩, ⟨.polynomial 101, [19, 112, 21, 114, 53], ⟨36, true, (203919/1000000)⟩⟩, ⟨.polynomial 92, [53, 61, 112, 18, 84], ⟨234, true, (195987/1000000)⟩⟩, ⟨.polynomial 11, [54, 6, 113, 59, 50], ⟨239, true, (2439/8000)⟩⟩, ⟨.polynomial 93, [22, 104, 15, 71, 91], ⟨345, true, (37253/250000)⟩⟩, ⟨.polynomial 15, [21, 107, 112, 110, 90], ⟨146, true, (252459/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (252459/1000000)⟩, ⟨345, true, (37253/250000)⟩, ⟨239, true, (2439/8000)⟩, ⟨234, true, (195987/1000000)⟩, ⟨36, true, (203919/1000000)⟩, ⟨26, true, (115921/1000000)⟩, ⟨189, true, (5333/12500)⟩, ⟨568, true, (56983/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 16, [11, 108, 113, 55, 91], ⟨156, true, (106243/500000)⟩⟩, ⟨.polynomial 113, [120, 32, 118, 0, 26], ⟨16, true, (106099/1000000)⟩⟩, ⟨.polynomial 114, [121, 36, 119, 9, 27], ⟨68, true, (181233/1000000)⟩⟩, ⟨.polynomial 75, [122, 50, 0, 38, 44], ⟨69, true, (124699/1000000)⟩⟩, ⟨.polynomial 76, [63, 37, 75, 113, 54], ⟨578, true, (157133/1000000)⟩⟩, ⟨.polynomial 21, [64, 112, 18, 114, 55], ⟨579, true, (181279/1000000)⟩⟩, ⟨.polynomial 24, [69, 15, 29, 122, 92], ⟨38, true, (78237/500000)⟩⟩, ⟨.polynomial 25, [0, 113, 22, 117, 102], ⟨358, true, (119119/1000000)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (119119/1000000)⟩, ⟨38, true, (78237/500000)⟩, ⟨579, true, (181279/1000000)⟩, ⟨578, true, (157133/1000000)⟩, ⟨69, true, (124699/1000000)⟩, ⟨68, true, (181233/1000000)⟩, ⟨16, true, (106099/1000000)⟩, ⟨156, true, (106243/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨358, true, (119119/1000000)⟩, ⟨38, true, (78237/500000)⟩, ⟨579, true, (181279/1000000)⟩, ⟨578, true, (157133/1000000)⟩, ⟨69, true, (124699/1000000)⟩, ⟨68, true, (181233/1000000)⟩, ⟨16, true, (106099/1000000)⟩, ⟨156, true, (106243/500000)⟩, ⟨146, true, (252459/1000000)⟩, ⟨345, true, (37253/250000)⟩, ⟨239, true, (2439/8000)⟩, ⟨234, true, (195987/1000000)⟩, ⟨36, true, (203919/1000000)⟩, ⟨26, true, (115921/1000000)⟩, ⟨189, true, (5333/12500)⟩, ⟨468, true, (68059/200000)⟩, ⟨389, true, (304541/1000000)⟩, ⟨129, true, (78951/250000)⟩, ⟨125, true, (238941/500000)⟩, ⟨235, true, (11359/31250)⟩, ⟨79, true, (81019/200000)⟩, ⟨18, true, (436253/1000000)⟩, ⟨48, true, (42523/100000)⟩, ⟨45, true, (453791/1000000)⟩, ⟨356, false, (17777/31250)⟩, ⟨34, true, (263561/500000)⟩, ⟨25, true, (23819/62500)⟩, ⟨24, true, (368161/1000000)⟩, ⟨124, true, (721009/1000000)⟩, ⟨35, true, (190409/250000)⟩, ⟨37, true, (290969/1000000)⟩, ⟨367, true, (80893/500000)⟩, ⟨237, true, (11093/62500)⟩, ⟨478, true, (133241/1000000)⟩, ⟨127, true, (377731/1000000)⟩, ⟨378, true, (118541/1000000)⟩, ⟨678, true, (57027/500000)⟩, ⟨569, true, (44189/250000)⟩, ⟨456, true, (267791/1000000)⟩, ⟨368, true, (162981/1000000)⟩, ⟨179, true, (752/3125)⟩, ⟨169, true, (32451/250000)⟩, ⟨568, false, (561247/1000000)⟩, ⟨369, false, (203141/500000)⟩, ⟨689, true, (204049/500000)⟩, ⟨679, true, (94731/500000)⟩, ⟨137, false, (70081/200000)⟩, ⟨134, false, (848507/1000000)⟩, ⟨135, true, (616987/1000000)⟩, ⟨289, true, (123811/250000)⟩, ⟨123, true, (352737/1000000)⟩, ⟨57, true, (37307/100000)⟩, ⟨137, true, (113473/500000)⟩, ⟨259, true, (126753/500000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨278, false, (294833554149/1000000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨49, false, (18639655481/25000000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 55, 56, 57, 59, 63, 64, 65, 67, 72, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 28, [50, 91, 79, 27, 84, 25, 67], ⟨236, true, (168133/1000000)⟩⟩, ⟨.polynomial 115, [38, 28, 84, 24, 54, 92, 66], ⟨256, true, (175503/1000000)⟩⟩, ⟨.polynomial 78, [89, 2, 38, 31, 7, 82, 26], ⟨78, true, (100903/500000)⟩⟩, ⟨.polynomial 32, [92, 55, 90, 51, 54, 82, 73], ⟨567, true, (189481/1000000)⟩⟩, ⟨.polynomial 79, [27, 39, 81, 34, 26, 84, 68], ⟨347, true, (144401/1000000)⟩⟩, ⟨.polynomial 33, [23, 83, 79, 37, 22, 85, 51], ⟨259, true, (64439/250000)⟩⟩, ⟨.polynomial 117, [27, 8, 20, 57, 94, 9, 69], ⟨157, true, (37909/125000)⟩⟩, ⟨.polynomial 102, [93, 48, 23, 91, 56, 86, 68], ⟨168, true, (154527/1000000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (154527/1000000)⟩, ⟨157, true, (37909/125000)⟩, ⟨259, true, (64439/250000)⟩, ⟨347, true, (144401/1000000)⟩, ⟨567, true, (189481/1000000)⟩, ⟨78, true, (100903/500000)⟩, ⟨256, true, (175503/1000000)⟩, ⟨236, true, (168133/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 94, [94, 48, 24, 42, 18, 81, 65], ⟨137, true, (114377/500000)⟩⟩, ⟨.polynomial 95, [38, 45, 89, 14, 60, 48, 51], ⟨37, true, (146571/500000)⟩⟩, ⟨.polynomial 103, [102, 54, 96, 14, 11, 93, 53], ⟨28, true, (157777/1000000)⟩⟩, ⟨.polynomial 81, [22, 84, 39, 46, 61, 44, 58], ⟨278, true, (111/625)⟩⟩, ⟨.polynomial 82, [62, 84, 29, 47, 22, 85, 70], ⟨139, true, (83601/250000)⟩⟩, ⟨.polynomial 104, [105, 15, 32, 33, 39, 91, 84], ⟨279, true, (28827/125000)⟩⟩, ⟨.polynomial 83, [37, 86, 91, 34, 36, 16, 78], ⟨479, true, (47063/250000)⟩⟩, ⟨.polynomial 85, [28, 104, 13], ⟨25, true, (48053/125000)⟩⟩]
def state64 : List Endpoint := [⟨25, true, (48053/125000)⟩, ⟨479, true, (47063/250000)⟩, ⟨279, true, (28827/125000)⟩, ⟨139, true, (83601/250000)⟩, ⟨278, true, (111/625)⟩, ⟨28, true, (157777/1000000)⟩, ⟨37, true, (146571/500000)⟩, ⟨137, true, (114377/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [28, 22, 95], ⟨13, true, (201509/500000)⟩⟩, ⟨.polynomial 42, [106, 104, 13], ⟨57, true, (375481/1000000)⟩⟩, ⟨.polynomial 120, [107, 82, 23], ⟨568, false, (11191/20000)⟩⟩, ⟨.polynomial 105, [83, 16, 22], ⟨57, false, (118711/250000)⟩⟩, ⟨.polynomial 105, [2, 84, 23], ⟨78, false, (301169/1000000)⟩⟩, ⟨.polynomial 105, [3, 18, 24], ⟨58, true, (36721/50000)⟩⟩, ⟨.polynomial 44, [109, 26, 67], ⟨79, true, (407161/1000000)⟩⟩, ⟨.polynomial 121, [28, 27, 67], ⟨89, true, (71403/100000)⟩⟩]
def state65 : List Endpoint := [⟨89, true, (71403/100000)⟩, ⟨79, true, (407161/1000000)⟩, ⟨58, true, (36721/50000)⟩, ⟨78, false, (301169/1000000)⟩, ⟨57, false, (118711/250000)⟩, ⟨568, false, (11191/20000)⟩, ⟨57, true, (375481/1000000)⟩, ⟨13, true, (201509/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨89, true, (71403/100000)⟩, ⟨79, true, (407161/1000000)⟩, ⟨58, true, (36721/50000)⟩, ⟨78, false, (301169/1000000)⟩, ⟨57, false, (118711/250000)⟩, ⟨568, false, (11191/20000)⟩, ⟨57, true, (375481/1000000)⟩, ⟨13, true, (201509/500000)⟩, ⟨25, true, (48053/125000)⟩, ⟨479, true, (47063/250000)⟩, ⟨279, true, (28827/125000)⟩, ⟨139, true, (83601/250000)⟩, ⟨278, true, (111/625)⟩, ⟨28, true, (157777/1000000)⟩, ⟨37, true, (146571/500000)⟩, ⟨137, true, (114377/500000)⟩, ⟨168, true, (154527/1000000)⟩, ⟨157, true, (37909/125000)⟩, ⟨259, true, (64439/250000)⟩, ⟨347, true, (144401/1000000)⟩, ⟨567, true, (189481/1000000)⟩, ⟨78, true, (100903/500000)⟩, ⟨256, true, (175503/1000000)⟩, ⟨236, true, (168133/1000000)⟩, ⟨38, true, (78237/500000)⟩, ⟨579, true, (181279/1000000)⟩, ⟨578, true, (157133/1000000)⟩, ⟨69, true, (124699/1000000)⟩, ⟨16, true, (106099/1000000)⟩, ⟨156, true, (106243/500000)⟩, ⟨146, true, (252459/1000000)⟩, ⟨345, true, (37253/250000)⟩, ⟨36, true, (203919/1000000)⟩, ⟨189, true, (5333/12500)⟩, ⟨468, true, (68059/200000)⟩, ⟨389, true, (304541/1000000)⟩, ⟨129, true, (78951/250000)⟩, ⟨235, true, (11359/31250)⟩, ⟨45, true, (453791/1000000)⟩, ⟨24, true, (368161/1000000)⟩, ⟨124, true, (721009/1000000)⟩, ⟨35, true, (190409/250000)⟩, ⟨367, true, (80893/500000)⟩, ⟨378, true, (118541/1000000)⟩, ⟨678, true, (57027/500000)⟩, ⟨456, true, (267791/1000000)⟩, ⟨179, true, (752/3125)⟩, ⟨137, false, (70081/200000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨378, false, (96458343879/500000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨249, false, (19255538719/25000000000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 36, 38, 39, 40, 41, 43, 47, 51, 52, 53, 55, 59, 60, 62, 64, 70, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 87, [21, 56, 64], ⟨79, false, (538977/1000000)⟩⟩, ⟨.polynomial 46, [24, 77, 72], ⟨123, true, (354133/1000000)⟩⟩, ⟨.polynomial 118, [24, 78, 31], ⟨125, true, (480989/1000000)⟩⟩, ⟨.polynomial 97, [15, 13, 67], ⟨289, true, (15663/31250)⟩⟩, ⟨.polynomial 98, [76, 19, 21], ⟨135, true, (312513/500000)⟩⟩, ⟨.polynomial 99, [77, 47, 25], ⟨356, true, (444267/1000000)⟩⟩, ⟨.polynomial 50, [78, 76, 31], ⟨359, true, (367279/1000000)⟩⟩, ⟨.polynomial 51, [54, 56, 72], ⟨138, false, (225161/500000)⟩⟩]
def state66 : List Endpoint := [⟨138, false, (225161/500000)⟩, ⟨359, true, (367279/1000000)⟩, ⟨356, true, (444267/1000000)⟩, ⟨135, true, (312513/500000)⟩, ⟨289, true, (15663/31250)⟩, ⟨125, true, (480989/1000000)⟩, ⟨123, true, (354133/1000000)⟩, ⟨79, false, (538977/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 52, [28, 13, 52], ⟨578, false, (51203/200000)⟩⟩, ⟨.polynomial 52, [29, 35, 53], ⟨568, true, (115167/250000)⟩⟩, ⟨.polynomial 89, [41], ⟨135, false, (212747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [74, 83, 17, 25, 74], ⟨37, false, (396803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [75, 84, 18, 26, 75], ⟨357, false, (196661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [76, 85, 19, 27, 20, 2], ⟨137, false, (86733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 85, 42, 46, 35, 57, 79], ⟨678, true, (114477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 86, 43, 47, 16, 85, 61], ⟨679, true, (38463/200000)⟩⟩]
def state67 : List Endpoint := [⟨679, true, (38463/200000)⟩, ⟨678, true, (114477/1000000)⟩, ⟨137, false, (86733/250000)⟩, ⟨357, false, (196661/1000000)⟩, ⟨37, false, (396803/1000000)⟩, ⟨135, false, (212747/250000)⟩, ⟨568, true, (115167/250000)⟩, ⟨578, false, (51203/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 87, 44, 48, 16, 51, 49], ⟨689, true, (409979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [77, 62, 98, 100, 56, 25], ⟨26, true, (23287/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [22, 38, 97, 99, 59, 32], ⟨36, true, (103291/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [23, 39, 98, 100, 21, 40], ⟨68, true, (183363/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [24, 40, 99, 101, 83, 7], ⟨356, false, (564863/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [25, 41, 100, 102, 82, 14, 91], ⟨369, false, (401247/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [26, 42, 101, 103, 79, 13], ⟨568, false, (278663/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [80, 13, 3, 104, 103, 89, 56], ⟨169, true, (65107/500000)⟩⟩]
def state68 : List Endpoint := [⟨169, true, (65107/500000)⟩, ⟨568, false, (278663/500000)⟩, ⟨369, false, (401247/1000000)⟩, ⟨356, false, (564863/1000000)⟩, ⟨68, true, (183363/1000000)⟩, ⟨36, true, (103291/500000)⟩, ⟨26, true, (23287/200000)⟩, ⟨689, true, (409979/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 50, 45, 30, 104, 90, 57], ⟨179, true, (243249/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [24, 9, 52, 104, 38, 37, 21], ⟨268, true, (221623/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [25, 10, 53, 105, 50, 69, 61], ⟨368, true, (16417/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [83, 10, 54, 7, 65, 96, 95], ⟨456, true, (67601/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [83, 99, 104, 51, 25, 23], ⟨156, true, (214649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 100, 105, 52, 47, 22, 95], ⟨569, true, (35641/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 39, 40, 107, 108, 103, 65], ⟨378, true, (59271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [81, 40, 101, 50, 29, 71, 67], ⟨127, true, (94681/250000)⟩⟩]
def state69 : List Endpoint := [⟨127, true, (94681/250000)⟩, ⟨378, true, (59271/500000)⟩, ⟨569, true, (35641/200000)⟩, ⟨156, true, (214649/1000000)⟩, ⟨456, true, (67601/250000)⟩, ⟨368, true, (16417/100000)⟩, ⟨268, true, (221623/1000000)⟩, ⟨179, true, (243249/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨127, true, (94681/250000)⟩, ⟨378, true, (59271/500000)⟩, ⟨569, true, (35641/200000)⟩, ⟨156, true, (214649/1000000)⟩, ⟨456, true, (67601/250000)⟩, ⟨368, true, (16417/100000)⟩, ⟨268, true, (221623/1000000)⟩, ⟨179, true, (243249/1000000)⟩, ⟨169, true, (65107/500000)⟩, ⟨568, false, (278663/500000)⟩, ⟨369, false, (401247/1000000)⟩, ⟨356, false, (564863/1000000)⟩, ⟨68, true, (183363/1000000)⟩, ⟨36, true, (103291/500000)⟩, ⟨26, true, (23287/200000)⟩, ⟨689, true, (409979/1000000)⟩, ⟨679, true, (38463/200000)⟩, ⟨678, true, (114477/1000000)⟩, ⟨137, false, (86733/250000)⟩, ⟨37, false, (396803/1000000)⟩, ⟨568, true, (115167/250000)⟩, ⟨138, false, (225161/500000)⟩, ⟨356, true, (444267/1000000)⟩, ⟨135, true, (312513/500000)⟩, ⟨289, true, (15663/31250)⟩, ⟨123, true, (354133/1000000)⟩, ⟨58, true, (36721/50000)⟩, ⟨78, false, (301169/1000000)⟩, ⟨57, true, (375481/1000000)⟩, ⟨25, true, (48053/125000)⟩, ⟨479, true, (47063/250000)⟩, ⟨139, true, (83601/250000)⟩, ⟨28, true, (157777/1000000)⟩, ⟨168, true, (154527/1000000)⟩, ⟨157, true, (37909/125000)⟩, ⟨347, true, (144401/1000000)⟩, ⟨567, true, (189481/1000000)⟩, ⟨256, true, (175503/1000000)⟩, ⟨236, true, (168133/1000000)⟩, ⟨38, true, (78237/500000)⟩, ⟨578, true, (157133/1000000)⟩, ⟨69, true, (124699/1000000)⟩, ⟨16, true, (106099/1000000)⟩, ⟨146, true, (252459/1000000)⟩, ⟨468, true, (68059/200000)⟩, ⟨235, true, (11359/31250)⟩, ⟨35, true, (190409/250000)⟩, ⟨367, true, (80893/500000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 26, 27, 28, 30, 34, 35, 38, 40, 41, 43, 45, 48, 49, 51, 52, 54, 55, 56, 58, 59, 60, 62, 66, 69, 73, 74, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 30, 68, 35, 69, 43, 8], ⟨167, true, (3791/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 37, 48, 71, 72, 68, 45], ⟨478, true, (26743/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 65, 42, 36, 47, 27, 78], ⟨237, true, (178759/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 66, 43, 37, 25, 72, 8], ⟨367, true, (163293/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [13, 21, 44, 40, 33, 18, 36], ⟨27, true, (2899/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [14, 22, 45, 41, 51, 18, 44], ⟨37, true, (36863/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [15, 23, 46, 42, 32, 18], ⟨78, true, (4051/20000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [16, 24, 47, 43, 16], ⟨567, false, (71429/250000)⟩⟩]
def state70 : List Endpoint := [⟨567, false, (71429/250000)⟩, ⟨78, true, (4051/20000)⟩, ⟨37, true, (36863/125000)⟩, ⟨27, true, (2899/15625)⟩, ⟨367, true, (163293/1000000)⟩, ⟨237, true, (178759/1000000)⟩, ⟨478, true, (26743/200000)⟩, ⟨167, true, (3791/31250)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 62, [73, 7], ⟨124, true, (360581/500000)⟩⟩, ⟨.polynomial 0, [4, 89, 84], ⟨24, true, (23221/62500)⟩⟩, ⟨.polynomial 90, [24, 89, 47], ⟨25, true, (192469/500000)⟩⟩, ⟨.polynomial 91, [5, 91, 46], ⟨34, true, (106461/200000)⟩⟩, ⟨.polynomial 100, [6, 40, 82], ⟨35, true, (152677/200000)⟩⟩, ⟨.polynomial 1, [94, 92, 17], ⟨45, true, (114101/250000)⟩⟩, ⟨.polynomial 63, [94, 7, 12], ⟨48, true, (85853/200000)⟩⟩, ⟨.polynomial 110, [94, 27, 35], ⟨58, true, (737031/1000000)⟩⟩]
def state71 : List Endpoint := [⟨58, true, (737031/1000000)⟩, ⟨48, true, (85853/200000)⟩, ⟨45, true, (114101/250000)⟩, ⟨35, true, (152677/200000)⟩, ⟨34, true, (106461/200000)⟩, ⟨25, true, (192469/500000)⟩, ⟨24, true, (23221/62500)⟩, ⟨124, true, (360581/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 122, [71, 9, 56], ⟨57, false, (4741/10000)⟩⟩, ⟨.polynomial 111, [59, 29, 50], ⟨18, true, (443989/1000000)⟩⟩, ⟨.polynomial 64, [95, 59, 34], ⟨79, true, (205007/500000)⟩⟩, ⟨.polynomial 123, [31, 60, 34], ⟨89, true, (718041/1000000)⟩⟩, ⟨.polynomial 119, [57, 94, 23], ⟨125, true, (30197/62500)⟩⟩, ⟨.polynomial 3, [95, 27, 54], ⟨128, true, (9383/20000)⟩⟩, ⟨.polynomial 68, [96, 95, 30], ⟨129, true, (158107/500000)⟩⟩, ⟨.polynomial 124, [93, 19, 59], ⟨356, true, (222887/500000)⟩⟩]
def state72 : List Endpoint := [⟨356, true, (222887/500000)⟩, ⟨129, true, (158107/500000)⟩, ⟨128, true, (9383/20000)⟩, ⟨125, true, (30197/62500)⟩, ⟨89, true, (718041/1000000)⟩, ⟨79, true, (205007/500000)⟩, ⟨18, true, (443989/1000000)⟩, ⟨57, false, (4741/10000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 70, [25, 92, 86], ⟨389, true, (152271/500000)⟩⟩, ⟨.polynomial 71, [90, 23, 42], ⟨468, true, (42649/125000)⟩⟩, ⟨.polynomial 112, [62, 66, 43], ⟨568, true, (461091/1000000)⟩⟩, ⟨.polynomial 72, [90, 34, 89], ⟨189, true, (429249/1000000)⟩⟩, ⟨.polynomial 5, [18, 107, 17, 109, 86], ⟨26, true, (29259/250000)⟩⟩, ⟨.polynomial 101, [16, 106, 23, 108, 12], ⟨36, true, (41519/200000)⟩⟩, ⟨.polynomial 11, [55, 5, 106, 61, 51], ⟨239, true, (38569/125000)⟩⟩, ⟨.polynomial 15, [22, 100, 105, 103, 84], ⟨146, true, (252489/1000000)⟩⟩]
def state73 : List Endpoint := [⟨146, true, (252489/1000000)⟩, ⟨239, true, (38569/125000)⟩, ⟨36, true, (41519/200000)⟩, ⟨26, true, (29259/250000)⟩, ⟨189, true, (429249/1000000)⟩, ⟨568, true, (461091/1000000)⟩, ⟨468, true, (42649/125000)⟩, ⟨389, true, (152271/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 16, [11, 101, 106, 55, 85], ⟨156, true, (215069/1000000)⟩⟩, ⟨.polynomial 113, [112, 32, 110, 0, 25], ⟨16, true, (109491/1000000)⟩⟩, ⟨.polynomial 114, [113, 51, 111, 7, 26], ⟨68, true, (93673/500000)⟩⟩, ⟨.polynomial 75, [114, 50, 0, 37, 44], ⟨69, true, (32079/250000)⟩⟩, ⟨.polynomial 125, [74, 38, 109, 12, 46], ⟨256, true, (22249/125000)⟩⟩, ⟨.polynomial 76, [65, 38, 30, 107, 56], ⟨578, true, (39911/250000)⟩⟩, ⟨.polynomial 21, [66, 106, 19, 108, 57], ⟨579, true, (92049/500000)⟩⟩, ⟨.polynomial 126, [67, 56, 116, 1, 66], ⟨567, true, (192021/1000000)⟩⟩]
def state74 : List Endpoint := [⟨567, true, (192021/1000000)⟩, ⟨579, true, (92049/500000)⟩, ⟨578, true, (39911/250000)⟩, ⟨256, true, (22249/125000)⟩, ⟨69, true, (32079/250000)⟩, ⟨68, true, (93673/500000)⟩, ⟨16, true, (109491/1000000)⟩, ⟨156, true, (215069/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨567, true, (192021/1000000)⟩, ⟨579, true, (92049/500000)⟩, ⟨578, true, (39911/250000)⟩, ⟨256, true, (22249/125000)⟩, ⟨69, true, (32079/250000)⟩, ⟨68, true, (93673/500000)⟩, ⟨16, true, (109491/1000000)⟩, ⟨156, true, (215069/1000000)⟩, ⟨146, true, (252489/1000000)⟩, ⟨239, true, (38569/125000)⟩, ⟨36, true, (41519/200000)⟩, ⟨26, true, (29259/250000)⟩, ⟨189, true, (429249/1000000)⟩, ⟨468, true, (42649/125000)⟩, ⟨389, true, (152271/500000)⟩, ⟨129, true, (158107/500000)⟩, ⟨128, true, (9383/20000)⟩, ⟨125, true, (30197/62500)⟩, ⟨89, true, (718041/1000000)⟩, ⟨79, true, (205007/500000)⟩, ⟨18, true, (443989/1000000)⟩, ⟨58, true, (737031/1000000)⟩, ⟨48, true, (85853/200000)⟩, ⟨45, true, (114101/250000)⟩, ⟨35, true, (152677/200000)⟩, ⟨34, true, (106461/200000)⟩, ⟨24, true, (23221/62500)⟩, ⟨37, true, (36863/125000)⟩, ⟨367, true, (163293/1000000)⟩, ⟨237, true, (178759/1000000)⟩, ⟨127, true, (94681/250000)⟩, ⟨378, true, (59271/500000)⟩, ⟨456, true, (67601/250000)⟩, ⟨368, true, (16417/100000)⟩, ⟨179, true, (243249/1000000)⟩, ⟨169, true, (65107/500000)⟩, ⟨568, false, (278663/500000)⟩, ⟨369, false, (401247/1000000)⟩, ⟨356, false, (564863/1000000)⟩, ⟨689, true, (409979/1000000)⟩, ⟨679, true, (38463/200000)⟩, ⟨678, true, (114477/1000000)⟩, ⟨137, false, (86733/250000)⟩, ⟨289, true, (15663/31250)⟩, ⟨123, true, (354133/1000000)⟩, ⟨57, true, (375481/1000000)⟩, ⟨28, true, (157777/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨128, false, (21861453873/31250000000)⟩, ⟨239, false, (279729/500000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨48, false, (690319/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 34, 36, 37, 40, 41, 44, 45, 47, 48, 49, 50, 51, 55, 56, 57, 58, 64, 65, 68, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 24, [46, 14, 18, 75, 49], ⟨38, true, (79229/500000)⟩⟩, ⟨.polynomial 25, [0, 67, 22, 71, 56], ⟨358, true, (377/3125)⟩⟩, ⟨.polynomial 127, [77, 14, 18, 16, 51], ⟨138, true, (252253/1000000)⟩⟩, ⟨.polynomial 28, [47, 83, 71, 29, 76, 28, 59], ⟨236, true, (84737/500000)⟩⟩, ⟨.polynomial 78, [80, 2, 45, 28, 9, 73, 42], ⟨78, true, (205417/1000000)⟩⟩, ⟨.polynomial 79, [28, 36, 71, 32, 27, 74, 59], ⟨347, true, (72831/500000)⟩⟩, ⟨.polynomial 33, [23, 73, 69, 35, 21, 75, 48], ⟨259, true, (1311/5000)⟩⟩, ⟨.polynomial 117, [27, 8, 19, 52, 84, 9, 60], ⟨157, true, (38643/125000)⟩⟩]
def state75 : List Endpoint := [⟨157, true, (38643/125000)⟩, ⟨259, true, (1311/5000)⟩, ⟨347, true, (72831/500000)⟩, ⟨78, true, (205417/1000000)⟩, ⟨236, true, (84737/500000)⟩, ⟨138, true, (252253/1000000)⟩, ⟨358, true, (377/3125)⟩, ⟨38, true, (79229/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 102, [83, 43, 22, 81, 51, 76, 59], ⟨168, true, (38897/250000)⟩⟩, ⟨.polynomial 94, [84, 43, 23, 39, 18, 71, 58], ⟨137, true, (229979/1000000)⟩⟩, ⟨.polynomial 95, [34, 51, 79, 15, 55, 43, 46], ⟨37, true, (74667/250000)⟩⟩, ⟨.polynomial 103, [92, 50, 86, 15, 10, 83, 48], ⟨28, true, (161491/1000000)⟩⟩, ⟨.polynomial 128, [56, 51, 9, 84, 87, 47, 62], ⟨369, true, (258383/1000000)⟩⟩, ⟨.polynomial 83, [36, 74, 79, 32, 35, 14, 67], ⟨479, true, (191421/1000000)⟩⟩, ⟨.polynomial 85, [25, 92, 17], ⟨25, true, (97007/250000)⟩⟩, ⟨.polynomial 96, [4, 60, 84], ⟨35, true, (767149/1000000)⟩⟩]
def state76 : List Endpoint := [⟨35, true, (767149/1000000)⟩, ⟨25, true, (97007/250000)⟩, ⟨479, true, (191421/1000000)⟩, ⟨369, true, (258383/1000000)⟩, ⟨28, true, (161491/1000000)⟩, ⟨37, true, (74667/250000)⟩, ⟨137, true, (229979/1000000)⟩, ⟨168, true, (38897/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 42, [94, 92, 16], ⟨57, true, (378021/1000000)⟩⟩, ⟨.polynomial 120, [95, 71, 22], ⟨568, false, (553437/1000000)⟩⟩, ⟨.polynomial 105, [72, 13, 20], ⟨57, false, (234361/500000)⟩⟩, ⟨.polynomial 105, [2, 73, 21], ⟨78, false, (148059/500000)⟩⟩, ⟨.polynomial 105, [3, 15, 22], ⟨58, true, (371541/500000)⟩⟩, ⟨.polynomial 44, [97, 25, 61], ⟨79, true, (413631/1000000)⟩⟩, ⟨.polynomial 121, [27, 26, 61], ⟨89, true, (725641/1000000)⟩⟩, ⟨.polynomial 87, [18, 76, 84], ⟨79, false, (267683/500000)⟩⟩]
def state77 : List Endpoint := [⟨79, false, (267683/500000)⟩, ⟨89, true, (725641/1000000)⟩, ⟨79, true, (413631/1000000)⟩, ⟨58, true, (371541/500000)⟩, ⟨78, false, (148059/500000)⟩, ⟨57, false, (234361/500000)⟩, ⟨568, false, (553437/1000000)⟩, ⟨57, true, (378021/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨79, false, (267683/500000)⟩, ⟨89, true, (725641/1000000)⟩, ⟨79, true, (413631/1000000)⟩, ⟨58, true, (371541/500000)⟩, ⟨78, false, (148059/500000)⟩, ⟨57, false, (234361/500000)⟩, ⟨568, false, (553437/1000000)⟩, ⟨57, true, (378021/1000000)⟩, ⟨35, true, (767149/1000000)⟩, ⟨25, true, (97007/250000)⟩, ⟨479, true, (191421/1000000)⟩, ⟨369, true, (258383/1000000)⟩, ⟨28, true, (161491/1000000)⟩, ⟨37, true, (74667/250000)⟩, ⟨137, true, (229979/1000000)⟩, ⟨168, true, (38897/250000)⟩, ⟨157, true, (38643/125000)⟩, ⟨259, true, (1311/5000)⟩, ⟨347, true, (72831/500000)⟩, ⟨78, true, (205417/1000000)⟩, ⟨236, true, (84737/500000)⟩, ⟨38, true, (79229/500000)⟩, ⟨567, true, (192021/1000000)⟩, ⟨579, true, (92049/500000)⟩, ⟨578, true, (39911/250000)⟩, ⟨256, true, (22249/125000)⟩, ⟨69, true, (32079/250000)⟩, ⟨16, true, (109491/1000000)⟩, ⟨156, true, (215069/1000000)⟩, ⟨146, true, (252489/1000000)⟩, ⟨36, true, (41519/200000)⟩, ⟨189, true, (429249/1000000)⟩, ⟨468, true, (42649/125000)⟩, ⟨389, true, (152271/500000)⟩, ⟨45, true, (114101/250000)⟩, ⟨24, true, (23221/62500)⟩, ⟨367, true, (163293/1000000)⟩, ⟨378, true, (59271/500000)⟩, ⟨456, true, (67601/250000)⟩, ⟨179, true, (243249/1000000)⟩, ⟨678, true, (114477/1000000)⟩, ⟨158, false, (192947650891/250000000000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨45, false, (15027765257/25000000000)⟩, ⟨39, false, (80782444527/100000000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 36, 37, 38, 47, 50, 52, 55, 56, 58, 65, 71, 72, 73, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 46, [20, 64, 59], ⟨123, true, (177737/500000)⟩⟩, ⟨.polynomial 118, [26, 65, 29], ⟨125, true, (486061/1000000)⟩⟩, ⟨.polynomial 98, [62, 16, 18], ⟨135, true, (632123/1000000)⟩⟩, ⟨.polynomial 99, [63, 39, 25], ⟨356, true, (224157/500000)⟩⟩, ⟨.polynomial 50, [64, 62, 27], ⟨359, true, (185049/500000)⟩⟩, ⟨.polynomial 52, [27, 11, 45], ⟨578, false, (246939/1000000)⟩⟩, ⟨.polynomial 52, [28, 30, 46], ⟨568, true, (233071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [58, 67, 14, 20, 58], ⟨37, false, (394263/1000000)⟩⟩]
def state78 : List Endpoint := [⟨37, false, (394263/1000000)⟩, ⟨568, true, (233071/500000)⟩, ⟨578, false, (246939/1000000)⟩, ⟨359, true, (185049/500000)⟩, ⟨356, true, (224157/500000)⟩, ⟨135, true, (632123/1000000)⟩, ⟨125, true, (486061/1000000)⟩, ⟨123, true, (177737/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [59, 68, 15, 21, 59], ⟨357, false, (37719/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 68, 36, 39, 28, 46, 62], ⟨678, true, (7199/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 69, 37, 40, 12, 68, 49], ⟨679, true, (97569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [61, 70, 38, 41, 12, 44, 42], ⟨689, true, (206723/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [60, 50, 81, 83, 47, 21], ⟨26, true, (58757/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [18, 35, 80, 82, 21, 26], ⟨36, true, (21147/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [19, 36, 81, 83, 17, 33], ⟨68, true, (188193/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [20, 37, 82, 84, 66, 6], ⟨356, false, (559339/1000000)⟩⟩]
def state79 : List Endpoint := [⟨356, false, (559339/1000000)⟩, ⟨68, true, (188193/1000000)⟩, ⟨36, true, (21147/100000)⟩, ⟨26, true, (58757/500000)⟩, ⟨689, true, (206723/500000)⟩, ⟨679, true, (97569/500000)⟩, ⟨678, true, (7199/62500)⟩, ⟨357, false, (37719/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [21, 38, 83, 85, 65, 11, 74], ⟨369, false, (395377/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [22, 39, 84, 86, 63, 11], ⟨568, false, (275957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 11, 3, 87, 86, 72, 49], ⟨169, true, (26101/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 43, 38, 26, 87, 73, 50], ⟨179, true, (30681/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [20, 9, 46, 87, 41, 57, 53], ⟨368, true, (165401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 9, 47, 6, 55, 78, 77], ⟨456, true, (683/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [66, 81, 86, 42, 20, 19], ⟨156, true, (217011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 82, 87, 43, 40, 18, 77], ⟨569, true, (35923/200000)⟩⟩]
def state80 : List Endpoint := [⟨569, true, (35923/200000)⟩, ⟨156, true, (217011/1000000)⟩, ⟨456, true, (683/2500)⟩, ⟨368, true, (165401/1000000)⟩, ⟨179, true, (30681/125000)⟩, ⟨169, true, (26101/200000)⟩, ⟨568, false, (275957/500000)⟩, ⟨369, false, (395377/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 34, 82, 42, 83, 53, 5], ⟨167, true, (121441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 47, 61, 85, 86, 82, 57], ⟨478, true, (67133/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 79, 50, 42, 22, 85, 5], ⟨367, true, (32963/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [9, 17, 51, 49, 36, 14, 39], ⟨27, true, (18927/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 18, 52, 50, 36, 14, 49], ⟨37, true, (12033/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [11, 19, 53, 51, 32, 14], ⟨78, true, (52379/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [12, 20, 54, 52, 12], ⟨567, false, (138543/500000)⟩⟩, ⟨.polynomial 62, [86, 6], ⟨124, true, (721291/1000000)⟩⟩]
def state81 : List Endpoint := [⟨124, true, (721291/1000000)⟩, ⟨567, false, (138543/500000)⟩, ⟨78, true, (52379/250000)⟩, ⟨37, true, (12033/40000)⟩, ⟨27, true, (18927/100000)⟩, ⟨367, true, (32963/200000)⟩, ⟨478, true, (67133/500000)⟩, ⟨167, true, (121441/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨124, true, (721291/1000000)⟩, ⟨567, false, (138543/500000)⟩, ⟨78, true, (52379/250000)⟩, ⟨37, true, (12033/40000)⟩, ⟨27, true, (18927/100000)⟩, ⟨367, true, (32963/200000)⟩, ⟨478, true, (67133/500000)⟩, ⟨167, true, (121441/1000000)⟩, ⟨569, true, (35923/200000)⟩, ⟨156, true, (217011/1000000)⟩, ⟨456, true, (683/2500)⟩, ⟨368, true, (165401/1000000)⟩, ⟨179, true, (30681/125000)⟩, ⟨568, false, (275957/500000)⟩, ⟨369, false, (395377/1000000)⟩, ⟨68, true, (188193/1000000)⟩, ⟨36, true, (21147/100000)⟩, ⟨689, true, (206723/500000)⟩, ⟨679, true, (97569/500000)⟩, ⟨678, true, (7199/62500)⟩, ⟨37, false, (394263/1000000)⟩, ⟨568, true, (233071/500000)⟩, ⟨135, true, (632123/1000000)⟩, ⟨123, true, (177737/500000)⟩, ⟨78, false, (148059/500000)⟩, ⟨57, true, (378021/1000000)⟩, ⟨369, true, (258383/1000000)⟩, ⟨28, true, (161491/1000000)⟩, ⟨168, true, (38897/250000)⟩, ⟨347, true, (72831/500000)⟩, ⟨236, true, (84737/500000)⟩, ⟨567, true, (192021/1000000)⟩, ⟨578, true, (39911/250000)⟩, ⟨256, true, (22249/125000)⟩, ⟨69, true, (32079/250000)⟩, ⟨16, true, (109491/1000000)⟩, ⟨389, true, (152271/500000)⟩, ⟨378, true, (59271/500000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (144956550669/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 29, 31, 36, 39, 43, 44, 47, 50, 52, 54, 56, 57, 58, 59, 65, 69, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 0, [4, 61, 56], ⟨24, true, (37527/100000)⟩⟩, ⟨.polynomial 91, [4, 62, 30], ⟨34, true, (539487/1000000)⟩⟩, ⟨.polynomial 100, [5, 27, 54], ⟨35, true, (385923/500000)⟩⟩, ⟨.polynomial 129, [19, 37, 29], ⟨39, true, (598169/1000000)⟩⟩, ⟨.polynomial 1, [66, 64, 14], ⟨45, true, (287/625)⟩⟩, ⟨.polynomial 63, [66, 7, 11], ⟨48, true, (218391/500000)⟩⟩, ⟨.polynomial 110, [66, 21, 27], ⟨58, true, (149467/200000)⟩⟩, ⟨.polynomial 122, [49, 9, 39], ⟨57, false, (464623/1000000)⟩⟩]
def state82 : List Endpoint := [⟨57, false, (464623/1000000)⟩, ⟨58, true, (149467/200000)⟩, ⟨48, true, (218391/500000)⟩, ⟨45, true, (287/625)⟩, ⟨39, true, (598169/1000000)⟩, ⟨35, true, (385923/500000)⟩, ⟨34, true, (539487/1000000)⟩, ⟨24, true, (37527/100000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 130, [43, 66, 15], ⟨17, true, (80983/250000)⟩⟩, ⟨.polynomial 111, [44, 24, 37], ⟨18, true, (56659/125000)⟩⟩, ⟨.polynomial 64, [68, 44, 28], ⟨79, true, (208227/500000)⟩⟩, ⟨.polynomial 123, [26, 45, 28], ⟨89, true, (145991/200000)⟩⟩, ⟨.polynomial 119, [45, 67, 21], ⟨125, true, (488003/1000000)⟩⟩, ⟨.polynomial 124, [65, 18, 44], ⟨356, true, (112459/250000)⟩⟩, ⟨.polynomial 112, [45, 46, 33], ⟨568, true, (466849/1000000)⟩⟩, ⟨.polynomial 72, [62, 27, 61], ⟨189, true, (53931/125000)⟩⟩]
def state83 : List Endpoint := [⟨189, true, (53931/125000)⟩, ⟨568, true, (466849/1000000)⟩, ⟨356, true, (112459/250000)⟩, ⟨125, true, (488003/1000000)⟩, ⟨89, true, (145991/200000)⟩, ⟨79, true, (208227/500000)⟩, ⟨18, true, (56659/125000)⟩, ⟨17, true, (80983/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 101, [13, 74, 19, 76, 8], ⟨36, true, (53677/250000)⟩⟩, ⟨.polynomial 15, [17, 68, 72, 70, 57], ⟨146, true, (126257/500000)⟩⟩, ⟨.polynomial 16, [5, 69, 73, 40, 58], ⟨156, true, (54347/250000)⟩⟩, ⟨.polynomial 113, [79, 26, 77, 0, 20], ⟨16, true, (113723/1000000)⟩⟩, ⟨.polynomial 114, [80, 39, 78, 5, 21], ⟨68, true, (195351/1000000)⟩⟩, ⟨.polynomial 125, [51, 29, 75, 7, 35], ⟨256, true, (182799/1000000)⟩⟩, ⟨.polynomial 76, [47, 59, 24, 74, 42], ⟨578, true, (163079/1000000)⟩⟩, ⟨.polynomial 21, [48, 73, 12, 75, 43], ⟨579, true, (187403/1000000)⟩⟩]
def state84 : List Endpoint := [⟨579, true, (187403/1000000)⟩, ⟨578, true, (163079/1000000)⟩, ⟨256, true, (182799/1000000)⟩, ⟨68, true, (195351/1000000)⟩, ⟨16, true, (113723/1000000)⟩, ⟨156, true, (54347/250000)⟩, ⟨146, true, (126257/500000)⟩, ⟨36, true, (53677/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨579, true, (187403/1000000)⟩, ⟨578, true, (163079/1000000)⟩, ⟨256, true, (182799/1000000)⟩, ⟨68, true, (195351/1000000)⟩, ⟨16, true, (113723/1000000)⟩, ⟨156, true, (54347/250000)⟩, ⟨146, true, (126257/500000)⟩, ⟨36, true, (53677/250000)⟩, ⟨189, true, (53931/125000)⟩, ⟨89, true, (145991/200000)⟩, ⟨79, true, (208227/500000)⟩, ⟨18, true, (56659/125000)⟩, ⟨17, true, (80983/250000)⟩, ⟨58, true, (149467/200000)⟩, ⟨48, true, (218391/500000)⟩, ⟨45, true, (287/625)⟩, ⟨39, true, (598169/1000000)⟩, ⟨35, true, (385923/500000)⟩, ⟨34, true, (539487/1000000)⟩, ⟨24, true, (37527/100000)⟩, ⟨37, true, (12033/40000)⟩, ⟨368, true, (165401/1000000)⟩, ⟨179, true, (30681/125000)⟩, ⟨568, false, (275957/500000)⟩, ⟨678, true, (7199/62500)⟩, ⟨123, true, (177737/500000)⟩, ⟨78, false, (148059/500000)⟩, ⟨57, true, (378021/1000000)⟩, ⟨28, true, (161491/1000000)⟩, ⟨389, true, (152271/500000)⟩, ⟨378, true, (59271/500000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨289, false, (18116285113/25000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨89, false, (833783/1000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨14, false, (690319/1000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨35, false, (216321/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 27, 35, 36, 37, 43, 47, 48, 49, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 81, 82, 83, 84, 86] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 126, [27, 24, 48, 1, 26], ⟨567, true, (198259/1000000)⟩⟩, ⟨.polynomial 24, [29, 30, 10, 48, 33], ⟨38, true, (40387/250000)⟩⟩, ⟨.polynomial 131, [15, 26, 5, 3, 25], ⟨78, true, (21369/100000)⟩⟩, ⟨.polynomial 28, [28, 54, 47, 22, 49, 21, 39], ⟨236, true, (1369/8000)⟩⟩, ⟨.polynomial 79, [19, 34, 46, 24, 18, 49, 39], ⟨347, true, (73779/500000)⟩⟩, ⟨.polynomial 117, [16, 5, 13, 32, 54, 6, 39], ⟨157, true, (157839/500000)⟩⟩, ⟨.polynomial 35, [4, 28, 35, 18, 22, 46, 40], ⟨137, true, (232593/1000000)⟩⟩, ⟨.polynomial 95, [24, 31, 52, 10, 34, 28, 30], ⟨37, true, (38411/125000)⟩⟩]
def state85 : List Endpoint := [⟨37, true, (38411/125000)⟩, ⟨137, true, (232593/1000000)⟩, ⟨157, true, (157839/500000)⟩, ⟨347, true, (73779/500000)⟩, ⟨236, true, (1369/8000)⟩, ⟨78, true, (21369/100000)⟩, ⟨38, true, (40387/250000)⟩, ⟨567, true, (198259/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 83, [23, 47, 50, 18, 22, 8, 43], ⟨479, true, (97921/500000)⟩⟩, ⟨.polynomial 96, [1, 36, 54], ⟨35, true, (778309/1000000)⟩⟩, ⟨.polynomial 42, [60, 58, 9], ⟨57, true, (384259/1000000)⟩⟩, ⟨.polynomial 120, [61, 46, 14], ⟨568, false, (68179/125000)⟩⟩, ⟨.polynomial 105, [47, 9, 13], ⟨57, false, (228507/500000)⟩⟩, ⟨.polynomial 105, [2, 48, 14], ⟨78, false, (57289/200000)⟩⟩, ⟨.polynomial 105, [3, 11, 15], ⟨58, true, (190257/250000)⟩⟩, ⟨.polynomial 118, [17, 61, 20], ⟨125, true, (493187/1000000)⟩⟩]
def state86 : List Endpoint := [⟨125, true, (493187/1000000)⟩, ⟨58, true, (190257/250000)⟩, ⟨78, false, (57289/200000)⟩, ⟨57, false, (228507/500000)⟩, ⟨568, false, (68179/125000)⟩, ⟨57, true, (384259/1000000)⟩, ⟨35, true, (778309/1000000)⟩, ⟨479, true, (97921/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 98, [61, 9, 10], ⟨135, true, (641271/1000000)⟩⟩, ⟨.polynomial 52, [16, 5, 41], ⟨578, false, (231989/1000000)⟩⟩, ⟨.polynomial 52, [17, 19, 42], ⟨568, true, (238261/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [57, 64, 8, 11, 57], ⟨37, false, (15521/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 64, 24, 27, 17, 50, 60], ⟨678, true, (116653/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [8, 20, 69, 71, 11, 13], ⟨36, true, (220913/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [9, 21, 70, 72, 7, 19], ⟨68, true, (3967/20000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [10, 22, 71, 73, 58, 5], ⟨568, false, (541651/1000000)⟩⟩]
def state87 : List Endpoint := [⟨568, false, (541651/1000000)⟩, ⟨68, true, (3967/20000)⟩, ⟨36, true, (220913/1000000)⟩, ⟨678, true, (116653/1000000)⟩, ⟨37, false, (15521/40000)⟩, ⟨568, true, (238261/500000)⟩, ⟨578, false, (231989/1000000)⟩, ⟨135, true, (641271/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨568, false, (541651/1000000)⟩, ⟨68, true, (3967/20000)⟩, ⟨36, true, (220913/1000000)⟩, ⟨678, true, (116653/1000000)⟩, ⟨37, false, (15521/40000)⟩, ⟨568, true, (238261/500000)⟩, ⟨135, true, (641271/1000000)⟩, ⟨125, true, (493187/1000000)⟩, ⟨58, true, (190257/250000)⟩, ⟨78, false, (57289/200000)⟩, ⟨57, true, (384259/1000000)⟩, ⟨35, true, (778309/1000000)⟩, ⟨479, true, (97921/500000)⟩, ⟨347, true, (73779/500000)⟩, ⟨236, true, (1369/8000)⟩, ⟨38, true, (40387/250000)⟩, ⟨567, true, (198259/1000000)⟩, ⟨578, true, (163079/1000000)⟩, ⟨256, true, (182799/1000000)⟩, ⟨146, true, (126257/500000)⟩, ⟨189, true, (53931/125000)⟩, ⟨378, true, (59271/500000)⟩, ⟨349, false, (89198713577/125000000000)⟩, ⟨123, false, (29949744843/62500000000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 19, 20, 22, 23, 25, 26, 30, 32, 54, 55, 57, 59, 61, 64, 65, 67, 68, 69, 70, 72, 73, 74] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [24, 5, 1, 34, 33, 27, 20], ⟨169, true, (523/4000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [24, 30, 32, 15, 8, 7], ⟨156, true, (22017/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [24, 14, 30, 15, 31, 21, 1], ⟨167, true, (24319/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [3, 6, 20, 19, 14, 5, 18], ⟨37, true, (1249/4000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [4, 7, 21, 20, 12, 5], ⟨78, true, (111809/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [5, 8, 22, 21, 5], ⟨567, false, (261919/1000000)⟩⟩, ⟨.polynomial 100, [2, 16, 36], ⟨35, true, (789509/1000000)⟩⟩, ⟨.polynomial 122, [17, 2, 24], ⟨58, true, (192739/250000)⟩⟩]
def state88 : List Endpoint := [⟨58, true, (192739/250000)⟩, ⟨35, true, (789509/1000000)⟩, ⟨567, false, (261919/1000000)⟩, ⟨78, true, (111809/500000)⟩, ⟨37, true, (1249/4000)⟩, ⟨167, true, (24319/200000)⟩, ⟨156, true, (22017/100000)⟩, ⟨169, true, (523/4000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 122, [32, 3, 25], ⟨57, false, (223543/500000)⟩⟩, ⟨.polynomial 119, [27, 40, 7], ⟨125, true, (495969/1000000)⟩⟩, ⟨.polynomial 112, [26, 27, 13], ⟨568, true, (477991/1000000)⟩⟩, ⟨.polynomial 101, [4, 43, 7, 45, 2], ⟨36, true, (11459/50000)⟩⟩, ⟨.polynomial 16, [2, 41, 43, 18, 35], ⟨156, true, (220709/1000000)⟩⟩, ⟨.polynomial 113, [47, 10, 45, 0, 7], ⟨16, true, (60771/500000)⟩⟩, ⟨.polynomial 114, [48, 17, 46, 3, 8], ⟨68, true, (211141/1000000)⟩⟩, ⟨.polynomial 76, [25, 36, 10, 45, 19], ⟨578, true, (170987/1000000)⟩⟩]
def state89 : List Endpoint := [⟨578, true, (170987/1000000)⟩, ⟨68, true, (211141/1000000)⟩, ⟨16, true, (60771/500000)⟩, ⟨156, true, (220709/1000000)⟩, ⟨36, true, (11459/50000)⟩, ⟨568, true, (477991/1000000)⟩, ⟨125, true, (495969/1000000)⟩, ⟨57, false, (223543/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨578, true, (170987/1000000)⟩, ⟨68, true, (211141/1000000)⟩, ⟨16, true, (60771/500000)⟩, ⟨36, true, (11459/50000)⟩, ⟨58, true, (192739/250000)⟩, ⟨568, false, (541651/1000000)⟩, ⟨678, true, (116653/1000000)⟩, ⟨78, false, (57289/200000)⟩, ⟨57, true, (384259/1000000)⟩, ⟨378, true, (59271/500000)⟩, ⟨58, false, (833783/1000000)⟩, ⟨13, false, (149330496399/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 4, 8, 16, 19, 25, 26, 37, 40, 41, 42, 45, 48, 50] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 126, [8, 6, 14, 0, 7], ⟨567, true, (212001/1000000)⟩⟩, ⟨.polynomial 131, [5, 7, 2, 1, 6], ⟨78, true, (232689/1000000)⟩⟩, ⟨.polynomial 42, [17, 16, 1], ⟨57, true, (398001/1000000)⟩⟩, ⟨.polynomial 105, [13, 1, 3], ⟨57, false, (430107/1000000)⟩⟩, ⟨.polynomial 105, [1, 14, 4], ⟨78, false, (52959/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [16, 18, 7, 8, 3, 14, 17], ⟨678, true, (59973/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 7,8, false⟩, [2, 5, 20, 21, 1, 6], ⟨678, false, (113313/1000000)⟩⟩]
def state90 : List Endpoint := [⟨678, false, (113313/1000000)⟩, ⟨678, true, (59973/500000)⟩, ⟨78, false, (52959/200000)⟩, ⟨57, false, (430107/1000000)⟩, ⟨57, true, (398001/1000000)⟩, ⟨78, true, (232689/1000000)⟩, ⟨567, true, (212001/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 1) (u := 0) (low := (59973/500000)) (high := (113313/1000000))
    hstate90 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(972471/2000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(152913/500000),false⟩)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmmppmpl.bounds_hold p hc hcut0 hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmplh
